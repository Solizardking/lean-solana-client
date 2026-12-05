/-
# Gallery / vector / devnet artifact entry point

Usage:
  lake env lean --run Metaplex/GalleryMain.lean -- gallery <dir>
  lake env lean --run Metaplex/GalleryMain.lean -- vectors <file>
  lake env lean --run Metaplex/GalleryMain.lean -- devnet <file>
-/

import Metaplex.Gallery
import Metaplex.Vectors

/-- `lake env` keeps a leading `--` in the argument list. Drop it. -/
def stripDash : List String → List String
  | "--" :: rest => rest
  | args => args

def main (args : List String) : IO Unit := do
  match stripDash args with
  | ["gallery", dir] =>
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir ++ "/index.html") Metaplex.Gallery.gallery
  | ["vectors", path] =>
    IO.FS.writeFile path Metaplex.Vectors.vectorsJson
  | ["devnet", path] =>
    IO.FS.writeFile path Metaplex.Vectors.devnetUnsignedJson
  | _ =>
    throw <| IO.userError
      "usage: GalleryMain gallery <dir> | vectors <file> | devnet <file>"
