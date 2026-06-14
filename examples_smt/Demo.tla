---------------------------- MODULE Demo ----------------------------

EXTENDS TLAPS

THEOREM ASSUME NEW A, NEW B, NEW C, NEW D,
         A /\ B,
         B => C,
         C <=> D
  PROVE  C
  <1>1. QED OBVIOUS
  














=============================================================================