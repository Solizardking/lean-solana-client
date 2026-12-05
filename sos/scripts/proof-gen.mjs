// node scripts/proof-gen.mjs NAME MODULE NAMESPACE > Spec/Auto/NAME.lean
// The theorem that the build Spec/Built/NAME.lean (scripts/spec-gen.mjs) refines the Lean source NAMESPACE.entrypoint
// (in MODULE), with its proof left to `refine_auto` (Spec/Auto.lean). What the tactic needs about this build is
// found here, in its decoded instructions: where lean-svm's account walk was compiled (`SkipLoopAt`, each one
// checked by the kernel).
import { readFileSync } from 'fs';
const [name, mod, ns] = process.argv.slice(2);
const built = readFileSync(`Spec/Built/${name}.lean`, 'utf8');
const body = built.slice(built.indexOf(`def ${name}Is`), built.indexOf(`theorem ${name}_insns`));
const is = [...body.matchAll(/^\s+(\..*?)[,\]]?$/gm)].map((m) => m[1]);
const loops = [];
for (let pc = 0; pc + 12 < is.length; pc++) {
  const m = is[pc].match(/^\.jmp true 0x10 (\d+) \(\.imm 0x0\) (\d+)$/), l = is[pc + 1].match(/^\.load 1 (\d+) (\d+) 0x0$/);
  if (!m || !l) continue;
  const [N, exit, T, C] = [m[1], m[2], l[1], l[2]];
  const want = [`.jmp true 0x10 ${N} (.imm 0x0) ${exit}`, `.load 1 ${T} ${C} 0x0`, `.jmp true 0x10 ${T} (.imm 0xff) ${pc + 6}`,
    `.alu true 0xb0 ${T} (.reg ${C})`, `.alu true 0x0 ${T} (.imm 0x8)`, `.ja ${pc + 10}`, `.load 8 ${T} ${C} 0x50`,
    `.alu true 0x0 ${T} (.imm 0x2867)`, `.alu true 0x50 ${T} (.imm 0xfffffffffffffff8)`, `.alu true 0x0 ${T} (.reg ${C})`,
    `.alu true 0x0 ${N} (.imm 0xffffffffffffffff)`, `.alu true 0xb0 ${C} (.reg ${T})`, `.ja ${pc}`];
  if (want.every((w, i) => is[pc + i] === w) && new Set([N, T, C]).size === 3) loops.push({ pc, exit, N, T, C });
}
// lean-svm's multiply-and-divide callee (Spec/MulDiv.lean's SlowAt and DivLoopAt, read from there): q ↦ p.
const norm = (x, env) => x.replace(/\((\w) \+ (\d+)\)/g, (_, v, k) => env[v] + +k).replace(/\b([pq])\b/g, (_, v) => env[v])
  .replace(/0x[0-9a-f]+|\d+/g, (n) => BigInt(n).toString());
const pattern = (name) => {
  const def = readFileSync('Spec/MulDiv.lean', 'utf8').split(`def ${name} `)[1].split('\n\n')[0];
  return [...def.matchAll(/is\.getD (\(\w \+ \d+\)|\w) \.bad = (.*?)(?: ∧)?$/gm)].map((m) => [m[1], m[2]]);
};
const at = (pat, env) => pat.every(([i, x]) => { const k = +norm(i, env); return k < is.length && norm(is[k], env) === norm(x, env); });
const slows = [];
for (let p = 0; p < is.length; p++) if (at(pattern('DivLoopAt'), { p }))
  for (let q = 0; q < is.length; q++) if (at(pattern('SlowAt'), { p, q })) slows.push({ q, p });
// Branches whose two paths meet again (a diamond, perhaps with diamonds inside): branch ↦ meeting point.
const heads = new Set([...loops.map((l) => l.pc), ...slows.flatMap((c) => [c.q, c.p])]), memo = new Map();
const walk = (p) => {
  const seq = [];
  while (seq.length < 400 && p < is.length && !seq.includes(p)) {
    seq.push(p);
    const x = is[p];
    if (/^\.(exit|bad|call)/.test(x)) break;
    let m;
    if ((m = x.match(/^\.ja (\d+)$/))) p = +m[1];
    else if (x.startsWith('.lddw')) p += 2;
    else if (x.startsWith('.jmp')) { const j = heads.has(p) ? null : join(p); if (j === null) break; p = j; }
    else p += 1;
  }
  return seq;
};
const join = (b) => {
  if (memo.has(b)) return memo.get(b);
  memo.set(b, null);
  const s1 = walk(+is[b].match(/(\d+)$/)[1]), s2 = new Set(walk(b + 1));
  const j = s1.find((p) => s2.has(p)) ?? null;
  memo.set(b, j);
  return j;
};
const joins = [];
is.forEach((x, b) => { if (x.startsWith('.jmp') && !heads.has(b) && join(b) !== null) joins.push(`${b} => ${join(b)}`); });
console.log(`import Spec.Auto
import Spec.Built.${name}
import ${mod}

/-! ${name}: the build refines its Lean source, proven by \`refine_auto\` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM
${loops.map((l) => `
theorem ${name}_loop_${l.pc} : SkipLoopAt Built.${name}Is ${l.pc} ${l.exit} ${l.N} ${l.T} ${l.C} := by simp [SkipLoopAt]`).join('')}${slows.map((c) => `
theorem ${name}_slow_${c.q} : SlowAt Built.${name}Is ${c.q} ${c.p} := by simp [SlowAt]
theorem ${name}_div_${c.p} : DivLoopAt Built.${name}Is ${c.p} := by simp [DivLoopAt]`).join('')}

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem ${name}_refines : Refines Built.${name} ${ns}.entrypoint := by
  refine_auto ${name} ${ns} [${loops.map((l) => `${name}_loop_${l.pc}`).join(', ')}]
    [${joins.join(', ')}]${slows.length ? ` calls [${slows.map((c) => `${name}_slow_${c.q} ${name}_div_${c.p}`).join(', ')}]` : ''}

end Spec.Auto`);
