import GaussFlow.John
import GaussFlow.CircleIntegral

/-!
# John's lemma in the plane

The argument for a centered John ellipse follows Plane/John.lean.
The area normalization determines the determinant of the final change of variables.
-/
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace CentroAffine.John
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {K : ConvexBody (E 2)}
theorem symmetric_image (hs : IsOriginSymmetric K) (T : E 2 ≃ₗ[ℝ] E 2) :
    IsOriginSymmetric (linearImage T.toLinearMap K) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨-x,hs _ hx,map_neg _ _⟩

private theorem centered_john (hs : IsOriginSymmetric K) (h0 : HasOriginInInterior K) :
    ∃ T : E 2 ≃ₗ[ℝ] E 2, Convex.IsAffineJohnPosition (linearImage T.toLinearMap K : Set (E 2)) := by
  obtain ⟨e,he⟩ := Convex.exists_affineEquiv_isAffineJohnPosition K.isCompact ⟨0,h0⟩
  let L := linearImage e.linear.toLinearMap K
  have hh (z : E 2) : e z = e.linear z + e 0 := by
    simpa only [vadd_eq_add, add_zero] using e.map_vadd 0 z
  have hi {x : E 2} (hx : x ∈ closedBall (0 : E 2) 1) : x - e 0 ∈ L := by
    obtain ⟨z,hz,rfl⟩ := he.1 hx
    exact ⟨z,hz,by rw [hh,add_sub_cancel_right]; rfl⟩
  refine ⟨e.linear,?_,?_⟩
  · intro x hx
    have hm := symmetric_image hs e.linear _ (hi (x := -x)
      (by simpa only [mem_closedBall_zero_iff, norm_neg] using hx))
    have hz := L.convex (hi hx) hm (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    convert hz using 1
    module
  · intro S v hv
    apply he.2 S (v + e 0)
    intro x hx
    obtain ⟨z,hz,heq⟩ := hv hx
    refine ⟨z,hz,?_⟩
    change e.linear z = S x + v at heq
    rw [hh,heq,add_assoc]

private theorem john_outer (hs : IsOriginSymmetric K)
    (hj : Convex.IsAffineJohnPosition (K : Set (E 2))) :
    (K : Set (E 2)) ⊆ closedBall 0 (Real.sqrt 2) := by
  obtain ⟨m,u,c,hu,hc,hcs,hid,_⟩ :=
    hj.exists_sum_rankOne_eq_id_and_sum_eq_zero K.convex K.isCompact
  intro x hx
  rw [mem_closedBall_zero_iff,Real.le_sqrt (norm_nonneg _) (by norm_num)]
  have he := congrArg (fun A : E 2 →L[ℝ] E 2 ↦ ⟪x,A x⟫) hid
  simp only [_root_.sum_apply,_root_.smul_apply,InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.id_apply,inner_sum,inner_smul_right,real_inner_self_eq_norm_sq] at he
  rw [← he]
  refine (Finset.sum_le_sum (g := fun i ↦ c i) ?_).trans_eq ?_
  · intro i _
    have hl := (hu i).2 (-x) (hs x hx)
    rw [inner_neg_left] at hl
    have hr := (hu i).2 x hx
    rw [real_inner_comm x (u i)]
    exact mul_le_of_le_one_right (hc i).le (by nlinarith)
  · simpa only [E,finrank_euclideanSpace_fin,Nat.cast_ofNat] using hcs

theorem normalized (hs : IsOriginSymmetric K) (h0 : HasOriginInInterior K)
    (hv : vol K = Real.pi) :
    ∃ T : E 2 ≃ₗ[ℝ] E 2, LinearMap.det T.toLinearMap = 1 ∧
      ∀ u, 1 / Real.sqrt 2 ≤ supportOnSphere (linearImage T.toLinearMap K) u ∧
        supportOnSphere (linearImage T.toLinearMap K) u ≤ Real.sqrt 2 := by
  obtain ⟨U,hU⟩ := centered_john hs h0
  have hc := john_outer (symmetric_image hs U) hU
  obtain ⟨S,hS,he⟩ := GaussFlow.Affine.orient (show 2 ≤ 2 from le_rfl) U
  have hi : unitBall 2 ≤ linearImage S.toLinearMap K := by
    intro x hx
    let y := S.symm x
    have hh : ‖U y‖ ≤ 1 := by
      rw [← he]
      simpa only [y,S.apply_symm_apply] using (mem_closedBall_zero_iff.mp hx)
    obtain ⟨z,hz,hzy⟩ := hU.1 (mem_closedBall_zero_iff.mpr hh)
    exact ⟨y,U.injective hzy ▸ hz,S.apply_symm_apply x⟩
  have ho : (linearImage S.toLinearMap K : Set (E 2)) ⊆ closedBall 0 (Real.sqrt 2) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (he z).le.trans (mem_closedBall_zero_iff.mp (hc ⟨z,hz,rfl⟩))
  have hr : 0 < Real.sqrt 2 := by positivity
  have hhi : linearImage S.toLinearMap K ≤ Real.sqrt 2 • unitBall 2 := by
    refine le_iff_supportOnSphere_le.mpr fun u => ?_
    rw [supportOnSphere_smul_body _ hr.le,supportOnSphere_unitBall,mul_one]
    exact (subset_closedBall_iff_supportOnSphere_le hr.le).mp ho u
  let d := LinearMap.det S.toLinearMap
  have hd : 0 < d := by unfold d; rw [hS]; exact abs_pos.mpr (GaussFlow.Affine.det_ne_zero U)
  have hV : vol (unitBall 2) = Real.pi := GaussFlow.disk_area
  have hd1 : 1 ≤ d := by
    have hi' := vol_mono hi
    rw [hV,vol_linearImage,hv,abs_of_pos hd] at hi'
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hi') Real.pi_pos
  have hd2 : d ≤ 2 := by
    have ho' := vol_mono hhi
    rw [vol_linearImage,vol_smul_of_nonneg hr.le,hV,hv,Real.sq_sqrt (by norm_num),
      abs_of_pos hd] at ho'
    exact le_of_mul_le_mul_right ho' Real.pi_pos
  let c := (Real.sqrt d)⁻¹
  have hdc : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hcp : 0 < c := inv_pos.mpr hdc
  have hcr : 1 / Real.sqrt 2 ≤ c := by
    rw [one_div]
    exact (inv_le_inv₀ hr hdc).mpr (Real.sqrt_le_sqrt hd2)
  have hc1 : c ≤ 1 := (inv_le_one₀ hdc).mpr (by simpa using Real.sqrt_le_sqrt hd1)
  let T := S.trans (LinearEquiv.smulOfNeZero ℝ (E 2) c hcp.ne')
  have he' : linearImage T.toLinearMap K = c • linearImage S.toLinearMap K := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨S z,⟨z,hz,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,rfl⟩
  refine ⟨T,?_,fun u => ?_⟩
  · change LinearMap.det (c • S.toLinearMap) = 1
    rw [LinearMap.det_smul,show Module.finrank ℝ (E 2) = 2 by simp [E]]
    change ((Real.sqrt d)⁻¹)^2 * d = 1
    rw [inv_pow,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']
  · have hlo := le_iff_supportOnSphere_le.mp hi u
    rw [supportOnSphere_unitBall] at hlo
    rw [he',supportOnSphere_smul_body _ hcp.le]
    exact ⟨hcr.trans (le_mul_of_one_le_right hcp.le hlo),
      (mul_le_of_le_one_left (zero_le_one.trans hlo) hc1).trans
        ((subset_closedBall_iff_supportOnSphere_le hr.le).mp ho u)⟩

end CentroAffine.John
