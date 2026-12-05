/-
# Deterministic gallery for prove.clawdcompute.us

`galleryHtml` is a pure function of the certificate list. No clock, no randomness.
-/

import Metaplex.Certificates

namespace Metaplex.Gallery

open Metaplex.Certificates
open Metaplex.Core

def creatorText (creators : List Creator) : String :=
  String.intercalate ", " (creators.map fun c =>
    creatorLabel c.address ++ " " ++ toString c.percentage ++ "%")

def card (c : Certificate) : String :=
  "<article class=\"plate\" id=\"cert-" ++ c.proofId ++ "\">" ++
  "<p class=\"index\">" ++ toString (c.index + 1) ++ "</p>" ++
  "<h2>" ++ c.proofId ++ "</h2>" ++
  "<dl>" ++
  "<dt>Basis points</dt><dd>" ++ toString c.royalties.basisPoints ++ "</dd>" ++
  "<dt>Creators</dt><dd>" ++ creatorText c.royalties.creators ++ "</dd>" ++
  "</dl>" ++
  "<p class=\"stamp\">Royalties enforced</p>" ++
  "</article>\n"

def css : String :=
  "<style>" ++
  "html{background:#1c1612;color:#1c1612;}" ++
  "body{margin:0;font-family:Palatino,\"Iowan Old Style\",Georgia,serif;" ++
  "background:#1c1612;color:#f4ead7;}" ++
  "header{padding:3.2rem 1.6rem 1rem;max-width:72rem;margin:0 auto;}" ++
  "header p.host{letter-spacing:.16em;text-transform:uppercase;" ++
  "font-family:ui-monospace,Menlo,monospace;font-size:.78rem;color:#e07a3d;margin:0;}" ++
  "h1{font-weight:500;font-size:2.4rem;margin:.4rem 0 .6rem;}" ++
  "header .lede{max-width:40rem;line-height:1.45;color:#d9cbb3;}" ++
  "ol{list-style:none;display:grid;grid-template-columns:repeat(auto-fill,minmax(16rem,1fr));" ++
  "gap:1rem;padding:1rem 1.6rem 3rem;max-width:72rem;margin:0 auto;}" ++
  "article.plate{background:#f4ead7;color:#1c1612;padding:1rem 1rem 1.1rem;" ++
  "border-top:6px solid #e07a3d;}" ++
  "article .index{font-family:ui-monospace,Menlo,monospace;font-size:.75rem;" ++
  "letter-spacing:.08em;margin:0;color:#8a5a32;}" ++
  "article h2{font-size:1.02rem;line-height:1.25;margin:.35rem 0 .7rem;" ++
  "font-family:ui-monospace,Menlo,monospace;font-weight:550;word-break:break-word;}" ++
  "dl{display:grid;grid-template-columns:7.2rem 1fr;gap:.2rem .6rem;margin:0;}" ++
  "dt{font-family:ui-monospace,Menlo,monospace;font-size:.72rem;letter-spacing:.06em;" ++
  "text-transform:uppercase;color:#6e5844;}" ++
  "dd{margin:0;font-size:.95rem;}" ++
  ".stamp{margin:.85rem 0 0;font-family:ui-monospace,Menlo,monospace;font-size:.72rem;" ++
  "letter-spacing:.12em;text-transform:uppercase;color:#9c3412;}" ++
  "</style>"

def galleryHtml (cs : List Certificate) : String :=
  "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n" ++
  "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n" ++
  "<title>Proof certificates</title>\n" ++ css ++ "\n</head>\n<body>\n" ++
  "<header>\n<p class=\"host\">prove.clawdcompute.us</p>\n" ++
  "<h1>Proof certificates</h1>\n" ++
  "<p class=\"lede\">" ++ toString cs.length ++
  " kernel-checked proofs, each one a Metaplex Core asset with an enforced royalties plugin.</p>\n" ++
  "</header>\n<ol id=\"certificates\">\n" ++
  String.intercalate "" (cs.map card) ++
  "</ol>\n</body>\n</html>\n"

def gallery : String :=
  galleryHtml certificates

end Metaplex.Gallery
