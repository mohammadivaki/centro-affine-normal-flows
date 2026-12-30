import CentroAffine.CurveAngles

/-! # The affine support function along the labels in (3.2) -/

noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace CentroAffine.Flow
open CentroAffine.Curve

variable {p T t : ℝ} {s : Family}

/-- Follow the point whose outer normal has angle x at time t. -/
def along (F : Flow p T s) (t x v : ℝ) : ℝ := sigma (s v) (angles F t v x)

theorem along_deriv (F : Flow p T s) (ht : t < T) (x : ℝ) :
    HasDerivAt (F.along t x) (material p s (fun v => sigma (s v)) t x) t := by
  let Q : Family := fun v => sigma (s v)
  have hd (y : ℝ) : ContDiffAt ℝ ∞ Q.uncurry (t,y) :=
    (F.smooth t ht y).mul ((smooth_r s t y (F.smooth t ht y)).rpow_const_of_ne
      (p := 1/3) ((F.oval t ht).radius y).ne')
  have h := material_deriv (s := s) (Q := Q) (θ := fun v => angles F t v x)
    ((hd _).differentiableAt (by simp)) (angles_deriv F ht ht x)
  rw [angles_self F ht x] at h
  exact h

/-- Lemma 3.2(1), differentiated in the actual moving parametrization. -/
theorem lemma_3_2 (F : Flow p T s) (ht : t < T) (x : ℝ) :
    let u := s t
    let z := sigma u
    deriv (F.along t x) t =
      z x ^ (1-3*p/(p+2)) * (-4/3 + (p/(p+2)+1)*(1-3*p/(p+2))*(dAff u z x)^2/z x +
        p/(p+2)*dAff u (dAff u z) x) :=
  (F.along_deriv ht x).deriv.trans (F.material_sigma ht x)

end CentroAffine.Flow
