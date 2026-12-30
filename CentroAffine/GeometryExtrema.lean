import CentroAffine.GeometryBase
import CentroAffine.GeometryConic

/-! # The extremal values of the normalized affine support function

For the estimate cited from [3, Lemma 10], the two comparison ellipses
have areas proportional to the 3/2 powers of the extreme values.
-/

noncomputable section
open Real Set Metric
open scoped ContDiff
open CurvatureImageIterations (vol vol_mono vol_linearImage_of_det_eq_one
  supportOnSphere_eq_innerSupportFun)
open UnifiedFlow.Polar (Body)

namespace CentroAffine
open CentroAffine.Geometry

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

private theorem compare_area {A : Body 1} (hs : CurvatureImageIterations.IsOriginSymmetric A.K)
    (hv : vol A.K = π) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (h : ∀ u, m ≤ affine A u ∧ affine A u ≤ M) :
    m ≤ 1 ∧ 1 ≤ M := by
  have hd (u : Direction) :
      m^3 ≤ LpStability.density (-2) A.K u ∧ LpStability.density (-2) A.K u ≤ M^3 := by
    have e : LpStability.density (-2) A.K u = affine A u ^ 3 := by
      rw [affine_cube,LpStability.density,show (1:ℝ) - -2 = ((3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast,supportOnSphere_eq_innerSupportFun]
      rfl
    rw [e]
    exact ⟨pow_le_pow_left₀ hm.le (h u).1 _,pow_le_pow_left₀ (affine_pos A u).le (h u).2 _⟩
  obtain ⟨T,ht,hi,ho⟩ := Conic.ellipse_chart A.smooth A.inside hs hm hM hd
  let R := M ^ (3/4 : ℝ)
  let a := m ^ (3/2 : ℝ) / R
  have hR : 0 < R := rpow_pos_of_pos hM _
  have ha : 0 < a := div_pos (rpow_pos_of_pos hm _) hR
  have hRR : R*R = M ^ (3/2 : ℝ) := by
    unfold R
    rw [← Real.rpow_add hM]
    norm_num
  have hRa : R*a = m ^ (3/2 : ℝ) := mul_div_cancel₀ _ hR.ne'
  have hii := vol_mono hi
  have hoo := vol_mono ho
  rw [vol_linearImage_of_det_eq_one ht,hv,Conic.area_axes hR ha,hRa] at hii
  rw [vol_linearImage_of_det_eq_one ht,hv,Conic.area_axes hR hR,hRR] at hoo
  have h₁ : m ^ (3/2 : ℝ) ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) pi_pos
  have h₂ : 1 ≤ M ^ (3/2 : ℝ) := le_of_mul_le_mul_right (by rwa [one_mul]) pi_pos
  rw [← Real.one_rpow (3/2:ℝ)] at h₁ h₂
  exact ⟨(Real.rpow_le_rpow_iff hm.le zero_le_one (by norm_num : (0:ℝ)<3/2)).mp h₁,
    (Real.rpow_le_rpow_iff zero_le_one hM.le (by norm_num : (0:ℝ)<3/2)).mp h₂⟩

theorem Planar.straddle {f : Profile} (h : Planar f) (ha : area f = π) :
    (∃ x, sigma f x ≤ 1) ∧ (∃ y, 1 ≤ sigma f y) := by
  obtain ⟨A,hs,rfl⟩ := h
  have hv : vol A.K = π := (area_eq A).symm.trans ha
  have hi : (univ : Set Direction).Nonempty := ⟨direction 0,mem_univ _⟩
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn hi (affine_cont A).continuousOn
  obtain ⟨v,_,hv'⟩ := isCompact_univ.exists_isMaxOn hi (affine_cont A).continuousOn
  obtain ⟨hl,hh⟩ := compare_area (A := A) hs hv (affine_pos A u) (affine_pos A v)
    (fun z => ⟨hu (mem_univ z),hv' (mem_univ z)⟩)
  obtain ⟨x,rfl⟩ := GaussFlow.Circle.surjective u
  obtain ⟨y,rfl⟩ := GaussFlow.Circle.surjective v
  exact ⟨⟨x,(sigma_eq A x).le.trans hl⟩,⟨y,hh.trans (sigma_eq A y).ge⟩⟩

end CentroAffine
