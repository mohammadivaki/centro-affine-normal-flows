import CentroAffine.GeometryBase
import GaussFlow.CriticalPosition

/-! # The area of the polar and the Blaschke–Santaló inequality -/

noncomputable section
open Real Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open CurvatureImageIterations (vol polarBody unitBall vol_unitBall_pos vol_polarBody
  hasOriginInInterior_translate_neg blaschke_santalo)

namespace CentroAffine
open CentroAffine.Geometry
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000

theorem Geometry.polar_eq (A : Body 1) :
    polarArea (support A) = vol (polarBody A.K A.inside) := by
  have he (u : Direction) : A.h u ^ (-((2:ℕ):ℝ)) = 1 / A.h u ^ 2 := by
    rw [Real.rpow_neg (A.h_pos u).le,Real.rpow_natCast,one_div]
  refine Eq.trans ?_ (vol_polarBody (by decide : 0 < 2) A.inside).symm
  change _ = 1 / ((2:ℕ):ℝ) * ∫ u, A.h u ^ (-((2:ℕ):ℝ)) ∂RadiiFlow.dω 1
  simp_rw [he]
  have hi := GaussFlow.Circle.integral (f := fun u => 1 / A.h u ^ 2)
    (continuous_const.div ((h_cont A).pow 2) (fun u => pow_ne_zero 2 (A.h_pos u).ne'))
  rw [← hi]
  simp only [Nat.cast_ofNat,one_div,inv_mul_eq_div,polarArea,integral]
  rfl

theorem Planar.santalo {f : Profile} (h : Planar f) :
    area f * polarArea f ≤ π^2 := by
  obtain ⟨A,hs,rfl⟩ := h
  have hc : UnifiedFlow.Centered (GaussFlow.Critical.index 1)
      (GaussFlow.Critical.one 1) A.h :=
    UnifiedFlow.centered_of_even _ (fun _ => rfl) (fun u => symmetric_support A hs u.val)
  have he := GaussFlow.Critical.santalo_of_centered (n := 1) A.inside hc
  obtain ⟨x,hx,hb⟩ := blaschke_santalo (show 2 ≤ 2 from le_rfl) A.K A.inside
  have hmin := he.2 x hx
  rw [GaussFlow.Affine.mean_polar (n := 2) le_rfl A.inside,
    GaussFlow.Affine.mean_polar (n := 2) le_rfl (hasOriginInInterior_translate_neg hx),
    div_le_div_iff_of_pos_right (vol_unitBall_pos 2)] at hmin
  have hd : vol (unitBall 2) = π := GaussFlow.disk_area
  rw [hd] at hb
  rw [show area (A.h ∘ GaussFlow.Circle.u) = _ from area_eq A,
    show polarArea (A.h ∘ GaussFlow.Circle.u) = _ from polar_eq A]
  exact (mul_le_mul_of_nonneg_left hmin (CurvatureImageIterations.vol_nonneg A.K)).trans hb

end CentroAffine
