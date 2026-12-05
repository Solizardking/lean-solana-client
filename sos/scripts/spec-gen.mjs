// node scripts/spec-gen.mjs PROGRAM.so NAME > Spec/Built/NAME.lean
// The program's instruction words, constants and entry as a Lean definition (`Spec.ofElf`, done here), so that
// a theorem about this exact build can be stated and the kernel can check it.
import { readFileSync } from 'fs';
const [file, name] = process.argv.slice(2);
const b = readFileSync(file);
const u64 = (o) => b.readBigUInt64LE(o), u32 = (o) => b.readUInt32LE(o);
const headers = b.readUInt16LE(56);
const constants = u32(64 + 4) === 4 && headers >= 2;
const ch = constants ? 64 + 56 : 64;
const textOff = Number(u64(ch + 8)), count = Number(u64(ch + 32)) / 8;
const ro = constants ? b.subarray(Number(u64(64 + 8)), Number(u64(64 + 8)) + Number(u64(64 + 32))) : Buffer.alloc(0);
const words = [];
for (let i = 0; i < count; i++) words.push('0x' + u64(textOff + 8 * i).toString(16).padStart(16, '0'));
// the decoded instructions (Spec.decode); the kernel checks this list against the words (`insns_eq`)
const M = (1n << 64n) - 1n;
const sext = (x, bits) => { const m = 1n << BigInt(bits - 1); return ((x ^ m) - m) & M; };
const hex = (x) => '0x' + x.toString(16);
const W = words.map(BigInt);
const src = (opc, s, imm) => (opc & 8n) ? `.reg ${s}` : `.imm ${hex(imm)}`;
const decode = (pc) => {
  const w = W[pc], opc = w & 0xffn, dst = (w >> 8n) & 15n, s = (w >> 12n) & 15n;
  const off = sext((w >> 16n) & 0xffffn, 16), imm32 = w >> 32n, imm = sext(imm32, 32);
  const cls = opc & 7n, op = opc & 0xf0n, target = (BigInt(pc + 1) + off) & M;
  const bad = op === 0n || op === 0x80n || op === 0x90n || op > 0xd0n;
  if (dst > 10n || s > 10n) return '.bad';
  if (cls === 6n) return bad ? '.bad' : `.jmp false ${hex(op)} ${dst} (${src(opc, s, imm)}) ${target}`;
  if (cls === 7n || cls === 4n) return (opc === 0xdcn || opc === 0xd4n || op > 0xc0n) ? '.bad' : `.alu ${cls === 7n} ${hex(op)} ${dst} (${src(opc, s, imm)})`;
  if (cls === 5n) {
    if (opc === 0x05n) return `.ja ${target}`;
    if (opc === 0x95n) return '.exit';
    if (opc === 0x85n && s === 1n) return `.call ${(BigInt(pc + 1) + imm) & M}`;
    if (opc === 0x85n && s === 0n) return `.syscall ${hex(imm32)}`;
    return bad ? '.bad' : `.jmp true ${hex(op)} ${dst} (${src(opc, s, imm)}) ${target}`;
  }
  if (opc === 0x18n) return `.lddw ${dst} ${hex(imm32 | (((W[pc + 1] ?? 0n) >> 32n) << 32n))}`;
  if (cls === 1n || cls === 2n || cls === 3n) {
    const width = opc & 0x18n, size = width === 0x18n ? 8 : width === 0n ? 4 : width === 8n ? 2 : 1;
    if ((opc & 0xe0n) !== 0x60n) return '.bad';
    if (cls === 1n) return `.load ${size} ${dst} ${s} ${hex(off)}`;
    return `.store ${size} ${dst} (${cls === 2n ? `.imm ${hex(imm)}` : `.reg ${s}`}) ${hex(off)}`;
  }
  return '.bad';
};
const insns = W.map((_, i) => decode(i));
const entry = Number((u64(24) - 0x100000000n) / 8n);
console.log(`import Spec.Sbpf

/-! ${file.split('/').pop()}: the build the theorems about \`${name}\` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def ${name} : Prog where
  code := #[${words.map((w, i) => (i % 4 === 0 ? '\n    ' : '') + w).join(', ')}]
  ro := ⟨#[${[...ro].join(', ')}]⟩
  entry := ${entry}

@[simp] theorem ${name}_entry : ${name}.entry = ${entry} := rfl

/-- The decoded instructions. -/
def ${name}Is : Array Insn := #[${insns.map((x) => '\n    ' + x).join(',')}]

/-- The words decode to them (checked by evaluation). -/
theorem ${name}_insns : ${name}.insns = ${name}Is := by decide +kernel

/-! Each instruction, for \`simp\` to find by its index. -/
${insns.map((x, i) => `@[simp high] theorem ${name}Is_${i} : ${name}Is.getD ${i} .bad = ${x} := by decide +kernel`).join('\n')}

end Spec.Built`);
