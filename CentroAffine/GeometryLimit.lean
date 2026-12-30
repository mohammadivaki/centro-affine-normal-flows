import CentroAffine.GeometryWeak
import CentroAffine.GeometryInvariance
import CentroAffine.GeometrySantalo
import GaussFlow.CriticalLimit

/-! # The limit ellipse and its 2-affine perimeter, Section 4 -/

noncomputable section
open Real Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open ConvexBody (areaMeasure)
open RadiiFlow (dω)
open CurvatureImageIterations (vol unitBall linearImage vol_linearImage
  supportOnSphere subset_closedBall_iff_supportOnSphere_le)
open GaussFlow.Transform (body)

namespace CentroAffine.Geometry
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

theorem ellipse_integral {K : ConvexBody Space} (hK : GaussFlow.IsEllipsoid K)
    (hv : vol K = π) :
    (∫ u, 1 / height K u ^ 2 ∂dω 1) = 2*π := by
  obtain ⟨T,he⟩ := hK
  have hd : vol (unitBall 2) = π := GaussFlow.disk_area
  have ht : |LinearMap.det T.toLinearMap| = 1 := by
    rw [he,vol_linearImage,hd] at hv
    exact mul_right_cancel₀ pi_pos.ne' (hv.trans (one_mul _).symm)
  have hp : GaussFlow.Affine.powerMean (GaussFlow.Critical.index 1) K = 1 := by
    rw [he,GaussFlow.Affine.mean_image T (show 2 ≤ 2 from le_rfl)
      (CurvatureImageIterations.hasOriginInInterior_unitBall _),
      GaussFlow.Affine.det_inverse,abs_inv,ht,inv_one,one_mul]
    exact GaussFlow.Critical.ball_mean 1
  have hi := CurvatureImageIterations.hasOriginInInterior_linearImage (A := T)
    (CurvatureImageIterations.hasOriginInInterior_unitBall 2)
  rw [← he] at hi
  have hpos := height_pos (K := K) hi
  have heq (u : Direction) : height K u ^ (GaussFlow.Critical.index 1) = 1 / height K u ^ 2 := by
    rw [Real.rpow_neg (hpos u).le,Real.rpow_natCast,one_div]
  change ((∫ u, height K u ^ (GaussFlow.Critical.index 1) ∂dω 1) / (dω 1).real univ) = 1 at hp
  simp_rw [heq] at hp
  rw [GaussFlow.Circle.mass,div_eq_one_iff_eq (by positivity)] at hp
  exact hp

theorem omega_two (A : Body 1) :
    omega 2 (support A) = ∫ u, affine A u ^ (3/2:ℝ) / A.h u ^ 2 ∂dω 1 := by
  rw [omega_integral,area_measure,integral_withDensity_eq_integral_toReal_smul
    (S_cont A).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (A.S_pos u).le,smul_eq_mul,← mul_assoc,
    ← mul_div_cancel_right₀ (A.S u * A.h u) (pow_ne_zero 2 (A.h_pos u).ne'),
    show A.S u * A.h u * A.h u ^ 2 = affine A u ^ 3 by rw [affine_cube]; ring,
    div_mul_eq_mul_div,← Real.rpow_natCast (affine A u) 3,← Real.rpow_add (affine_pos A u)]
  norm_num

theorem ellipse_limit {B : ℕ → Body 1} {K : ConvexBody Space}
    (hB : Tendsto (fun i => (B i).K) atTop (𝓝 K))
    (hv : ∀ i, vol (B i).K = π)
    (hl : ∀ i u, 1 / Real.sqrt 2 ≤ (B i).h u)
    (hc : TendstoUniformly (fun i => affine (B i)) (fun _ => 1) atTop) :
    GaussFlow.IsEllipsoid K ∧ Tendsto (fun i => omega 2 (support (B i))) atTop (𝓝 (2*π)) := by
  have hi := UnifiedFlow.WeakMeasure.limit_inside hB (by positivity : 0 < 1 / Real.sqrt 2) hl
  have he := petty hi one_pos (weak_equation hB hi hl hc)
  have ha : vol K = π :=
    tendsto_nhds_unique (UnifiedFlow.Image.continuous_vol.continuousAt.tendsto.comp hB)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hv i).symm))
  have hg : Continuous (fun t : ℝ => t ^ (3/2:ℝ)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  have hlim := integral_limit hB hi hl hc 2 (1 : C(Direction,ℝ)) hg (Real.one_rpow _)
  simp only [one_apply,one_mul,ellipse_integral he ha] at hlim
  exact ⟨he,hlim.congr' (Eventually.of_forall fun i => (omega_two (B i)).symm)⟩

end CentroAffine.Geometry

namespace CentroAffine
open CentroAffine.Geometry

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

/-- John normalization, Blaschke selection, the weak equation and the
limit of the 2-affine perimeter, as on p. 1197. -/
theorem Planar.subsequence {f : ℕ → Profile} (hf : ∀ i, Planar (f i))
    (ha : ∀ i, area (f i) = π)
    (hc : TendstoUniformly (fun i => sigma (f i)) (fun _ => 1) atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun i => omega 2 (f (k i))) atTop (𝓝 (2*π)) := by
  choose A hs he using hf
  have hv (i : ℕ) : vol (A i).K = π := by
    exact (area_eq (A i)).symm.trans ((congrArg area (he i).symm).trans (ha i))
  choose T hT hh using fun i => John.normalized (hs i) (A i).inside (hv i)
  let B i := body (T i) (A i)
  have hlo (i : ℕ) (u : Direction) : 1 / Real.sqrt 2 ≤ (B i).h u := (hh i u).1
  have hin (i : ℕ) : ((B i).K : Set Space) ⊆ closedBall 0 (Real.sqrt 2) :=
    (subset_closedBall_iff_supportOnSphere_le (Real.sqrt_nonneg _)).mpr (fun u => (hh i u).2)
  obtain ⟨K,_,k,hk,hK⟩ :=
    (ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : Space) (Real.sqrt 2))).tendsto_subseq
      (x := fun i => (B i).K) hin
  have hσ : TendstoUniformly (fun i => affine (B (k i))) (fun _ => 1) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hk.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hc ε hε)] with i hi
    intro u
    obtain ⟨x,hx⟩ := GaussFlow.Circle.surjective (GaussFlow.Transform.direction (T (k i)) u)
    have hσi : affine (B (k i)) u = sigma (f (k i)) x :=
      (sigma_map (A (k i)) _ (hT (k i)) u).trans (by
        rw [← hx,he (k i)]
        exact (sigma_eq (A (k i)) x).symm)
    rw [hσi]
    exact hi x
  have hvol (i : ℕ) : vol (B i).K = π :=
    (CurvatureImageIterations.vol_linearImage_of_det_eq_one (hT i) (A i).K).trans (hv i)
  obtain ⟨_,hlim⟩ := ellipse_limit (B := fun i => B (k i)) hK (fun i => hvol (k i))
    (fun i => hlo (k i)) hσ
  exact ⟨k,hk,hlim.congr' (Eventually.of_forall fun i =>
    (omega_SL (A (k i)) (T (k i)) (hT (k i)) 2).trans (congrArg (omega 2) (he (k i)).symm))⟩

end CentroAffine
