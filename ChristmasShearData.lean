module

public import AffData

@[expose] public section

open Finset Real
noncomputable section
namespace Page.Affine

/-- The reversed shear preserves the coefficient one in each primary term. -/
def skew (x y z : ℝ) : ℝ := 0.9999854*x + 0.000025*(y+z)
def shearCopy (a b x y z : ℝ) : ℝ :=
  Q (skew x y z + a) (skew y z x + b) (skew z x y + b)
def shearCycle (a b x y z : ℝ) : ℝ :=
  (shearCopy a b x y z + shearCopy a b y z x + shearCopy a b z x y) / 3
def shearQ (x y z : ℝ) : ℝ :=
  0.9988*shearCycle (-0.0154115) 0.0112258 x y z + 0.0012*shearCycle (-1.4886664) (-1.6) x y z
def shearConst : ℝ := 0.738610939646
def shearMain (x : Rates) (i : Col) :=
  Real.exp (0.0423480730+x i+0.2920280368*((∑ j, x j)-x i))
def shearExtra (x : Rates) (i : Col) :=
  Real.exp (-10.146671016-0.29999562*x i-0.0000075*((∑ j,x j)-x i))+
  Real.exp (-14.474658762-0.29995637*x i+0.785000664*((∑ j,x j)-x i))
end Page.Affine
