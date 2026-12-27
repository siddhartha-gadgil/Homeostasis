"""Generate the remaining transfer prisms of notes 146, 150 and 151."""
from pathlib import Path
import sys

import emit_face
import emit_tile

TILES = [[16, 50, 0, 200], [50, 200, 0, 200], [50, 200, 200, 600],
         [16, 50, 200, 600], [16, 50, 600, 720], [50, 100, 600, 700],
         [100, 200, 600, 700]]
BANDS = [[700, 800, 100, 200], [720, 800, 24, 50], [700, 800, 50, 100]]

if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(exist_ok=True, parents=True)
    for i, box in enumerate(TILES, 1):
        name = f"tile{i}"
        (out / f"Face{name.title()}.lean").write_text(emit_tile.emit(name, box))
    for i, box in enumerate(BANDS, 1):
        if "--tiles" in sys.argv and i != 2:
            continue
        name = f"band{i}"
        (out / f"Face{name.title()}.lean").write_text(emit_face.emit(name, box))
