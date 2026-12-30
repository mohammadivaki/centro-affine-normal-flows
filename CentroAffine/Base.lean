module

public import Mathlib

/-! # The support function in Gauss coordinates

Time precedes the normal angle. The radius is computed from the support
function. An open time interval allows differentiation at every slice.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace CentroAffine

abbrev Profile := ℝ → ℝ
abbrev Family := ℝ → Profile

def r (u : Profile) (x : ℝ) : ℝ := deriv (deriv u) x + u x

def speed (p : ℝ) (u : Profile) (x : ℝ) : ℝ :=
  u x ^ (1 - 3*p/(p+2)) * r u x ^ (-(p/(p+2)))

def sigma (u : Profile) (x : ℝ) : ℝ := u x * r u x ^ (1/3 : ℝ)

def ds (u : Profile) (x : ℝ) : ℝ := r u x ^ (2/3 : ℝ)

def dAff (u f : Profile) (x : ℝ) : ℝ := deriv f x / ds u x

def integral (f : Profile) : ℝ := ∫ x in (0:ℝ)..2*π, f x

def affInt (u f : Profile) : ℝ := integral (fun x => f x * ds u x)

def area (u : Profile) : ℝ := affInt u (sigma u) / 2

def polarArea (u : Profile) : ℝ := integral (fun x => 1 / u x ^ 2) / 2

def omega (l : ℝ) (u : Profile) : ℝ :=
  affInt u (fun x => sigma u x ^ (1 - 3*l/(l+2)))

def normalize (u : Profile) : Profile := fun x => Real.sqrt (π / area u) * u x

structure Oval (u : Profile) : Prop where
  smooth : ContDiff ℝ ∞ u
  pos : ∀ x, 0 < u x
  radius : ∀ x, 0 < r u x
  periodic : Function.Periodic u π

structure Flow (p T : ℝ) (s : Family) : Prop where
  smooth : ∀ t < T, ∀ x, ContDiffAt ℝ ∞ s.uncurry (t,x)
  oval : ∀ t < T, Oval (s t)
  eqn : ∀ t < T, ∀ x, HasDerivAt (fun a => s a x) (-speed p (s t) x) t

end CentroAffine
