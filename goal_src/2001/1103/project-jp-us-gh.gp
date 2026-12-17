;; goal-reference/jak1/20011103b, goal-reference/jak1/20011103c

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
