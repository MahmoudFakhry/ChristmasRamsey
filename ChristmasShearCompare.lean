module

public import ChristmasShearRaw

@[expose] public section

namespace Page.Affine.ShearCert
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

private theorem checked : Packed.check mixed expanded = true := by
  decide +kernel

theorem identity (x y z : ℝ) :
    shearQ x y z - shearConst = expanded.val x y z :=
  (mixed_val x y z).symm.trans (Packed.sound _ _ checked x y z)
#print axioms identity
end Page.Affine.ShearCert
