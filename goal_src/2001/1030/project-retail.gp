;; goal-reference/jak1/20011030a, goal-reference/jak1/20011030d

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
  ("types-h" kernel))
