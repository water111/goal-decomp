;; goal-reference/jak1/20011103b, goal-reference/jak1/20011103c

(compiler-settings
  (bugfix-negative-constant #t))

(package kernel
  "gcommon"
  ("gstring-h" "gcommon")
  ("gkernel-h" "gcommon")
  ("gkernel" "gkernel-h" "gstring-h" "gcommon")
  ("pskernel" "gcommon")
  ("gstring" "gcommon" "gstring-h")
  ("dgo-h" "gcommon")
  ("gstate" "gkernel" "gkernel-h" "gcommon")
  )

(library engine
  ("types-h" kernel)
  ("vu1-macros" kernel)
  (library math
    ("math" kernel)
    ("vector-h" kernel)
    ("gravity-h" "types-h" kernel)
    ("bounding-box-h" "vector-h" kernel)
    ("matrix-h" "vector-h" kernel)
    ("quaternion-h" "vector-h" kernel)
    ("euler-h" "vector-h" kernel)
    ("transform-h" "vector-h" kernel)
    ("geometry-h" "quaternion-h" "vector-h" kernel)
    ("trigonometry-h" "vector-h" kernel)
    ("transformq-h" "trigonometry-h" "types-h" "vector-h" "transform-h" "quaternion-h" kernel)
    ("bounding-box" "bounding-box-h")
    ("matrix" "matrix-h" "trigonometry-h")
    ("transform" "transform-h" "matrix")
    ("quaternion" "geometry-h" "quaternion-h" "matrix" "math")
    ("euler" "euler-h" "quaternion")
    ("geometry" "types-h" "geometry-h" "quaternion" "vector-h")
    ("trigonometry" "trigonometry-h" "types-h" "math")
    ("vector" "display-h" "trigonometry"))
  (library sound
    ("gsound-h" "types-h" "vector-h"))
  (library ps2
    ("timer-h" "types-h" "math")
    ("timer" "timer-h")
    ("vif-h" kernel)
    ("video-h" "dma-h")
    ("vu1-user-h" "types-h")
    (library dma
      ("dma-h" "vif-h")
      ("dma" "dma-h")
      ("dma-buffer" "dma")
      ("dma-bucket" "dma-buffer")
      ("dma-disasm" "dma-buffer"))
    ("pad" "types-h" "trigonometry-h")
    ("gs" "video-h" "dma-buffer" "math" "vector-h"))
  (library load
    ("file-io" kernel)
    ("loader-h" "types-h"))
  (library level
    ("level-h" "loader-h" "texture-h" "vu1-user-h"))
  (library gfx
    ("display-h" "gs" "timer-h" "dma-bucket")
    ("texture-h" "file-io" "types-h" "gs")
    ("math-camera-h" "matrix-h" "quaternion-h")
    ("math-camera" "math-camera-h" "vector" "quaternion" "transform-h" "pad")
    ("font-h" "math-camera-h" "texture-h" "dma-buffer" "math")
    ("decomp-h" kernel)
    ("display" "display-h" "timer" "font-h" "vu1-user-h"))
  ("connect" "display-h" "types-h")
  (library ui
    ("text-h" "font-h"))
  (library game
    ("settings-h" "connect"))
  (library debug
    ("capture" "gs" "file-io" "video-h")
    ("memory-usage-h" "level-h"))
  ("texture" "texture-h" "font-h" "display-h" "memory-usage-h")
  ("main-h" "types-h" "math")
  (library anim
    ("mspace-h" "matrix-h"))
  (library drawable
    ("drawable-h" "display-h" "vector-h")
    ("drawable-group-h" "drawable-h")
    ("drawable-inline-array-h" "drawable-h")
    ("draw-node-h" "drawable-inline-array-h")
    ("drawable-tree-h" "drawable-group-h")
    ("drawable-actor-h" "drawable-tree-h" "drawable-inline-array-h")
    ("drawable-ambient-h" "drawable-tree-h" "drawable-inline-array-h" "text-h" "gsound-h")))
