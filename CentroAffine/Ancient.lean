import CentroAffine.AreaGrowth
import CentroAffine.Perimeter
import CentroAffine.GeometryLength
import CentroAffine.Uniform
import CentroAffine.GeometryLimit

/-! # Corollaries 3.8–3.10 and the argument of §4 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

namespace Flow

/-- Corollary 3.8, with arbitrary terminal slice a. -/
theorem inverse_bound (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t))
    {a : ℝ} (ha : a < T) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ≤ a, 1 / omega 2 (s t) ^ 4 < b := by
  obtain ⟨D,hD,h⟩ := length_position
  apply inverse_of_position F hp ha hD
  intro t ht
  have hT := ht.trans_lt ha
  obtain ⟨g,hg,hA,ho,hs,hσ⟩ := h (P t hT).normalize (F.oval t hT).area_normalize
  exact ⟨g,hg.oval,hA,ho,hs,hσ⟩

/-- Corollary 3.9 for an ancient solution. -/
theorem liminf_zero (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t)) :
    liminf (fun t => dissipation p (s t)) atBot = 0 := by
  have h : T-1 < T := by linarith
  exact F.corollary_3_9 hp h (F.inverse_bound hp P h) (F.log_area_unbounded hp P)

/-- Corollary 3.10. The convergence is uniform in the normal angle. -/
theorem corollary_3_10 (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t)) :
    ∃ τ : ℕ → ℝ, (∀ i, τ i < T) ∧ Tendsto τ atTop atBot ∧
      TendstoUniformly (fun i => sigma (normalize (s (τ i)))) (fun _ => 1) atTop := by
  have h : T-1 < T := by linarith
  obtain ⟨τ,hτ,ht,hd⟩ := F.dissipation_seq hp h (F.inverse_bound hp P h)
    (F.log_area_unbounded hp P)
  exact ⟨τ,fun i => (hτ i).trans_lt h,ht,uniform_of_dissipation F hp P h hτ hd⟩

/-- The John transformations and the weak equation for the limit in §4
yield a sequence along which the 2-affine perimeter tends to 2π. -/
theorem perimeter_limit (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t)) :
    ∃ τ : ℕ → ℝ, (∀ i, τ i < T) ∧ Tendsto τ atTop atBot ∧
      Tendsto (fun i => omega 2 (s (τ i))) atTop (𝓝 (2*π)) := by
  obtain ⟨τ,hτ,ht,hσ⟩ := F.corollary_3_10 hp P
  obtain ⟨k,hk,hk'⟩ := Planar.subsequence (f := fun i => normalize (s (τ i)))
    (fun i => (P _ (hτ i)).normalize) (fun i => (F.oval _ (hτ i)).area_normalize) hσ
  exact ⟨τ ∘ k,fun i => hτ (k i),ht.comp hk.tendsto_atTop,
    hk'.congr' (Eventually.of_forall fun i => (F.oval _ (hτ (k i))).omega_two_normalize)⟩

theorem maximal_perimeter (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t))
    (ht : t < T) : omega 2 (s t) = 2*π := by
  obtain ⟨τ,hτ,htop,hlim⟩ := F.perimeter_limit hp P
  refine le_antisymm ((F.oval _ ht).omega_two_le (P t ht).santalo) ?_
  apply le_of_tendsto hlim
  filter_upwards [htop.eventually (eventually_le_atBot t)] with i hi
  exact F.omega_two_mono hp (hτ i) ht hi

/-- Equality in Lemma 3.7 forces the affine support to be constant. -/
theorem sigma_constant (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t))
    (ht : t < T) (x : ℝ) : sigma (s t) x = sigma (s t) 0 := by
  have hc : (fun v => omega 2 (s v)) =ᶠ[𝓝 t] fun _ => 2*π := by
    filter_upwards [gt_mem_nhds ht] with v hv using F.maximal_perimeter hp P hv
  have hd : deriv (fun v => omega 2 (s v)) t = 0 :=
    hc.deriv_eq.trans (deriv_const _ _)
  have hu := F.oval _ ht
  have h := hu.power_oscillation (exponent p) x 0
  rw [F.energy_zero hp ht hd,mul_zero] at h
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  have he' := congrArg (fun z : ℝ => z ^ (exponent p)⁻¹) he
  simpa only [Real.rpow_rpow_inv (hu.sigma_pos x).le (exponent_neg hp).ne,
    Real.rpow_rpow_inv (hu.sigma_pos 0).le (exponent_neg hp).ne] using he'

theorem ellipse (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t))
    (ht : t < T) (A : UnifiedFlow.Polar.Body 1)
    (hA : s t = A.h ∘ GaussFlow.Circle.u) : GaussFlow.IsEllipsoid A.K :=
  (P t ht).ellipse (F.sigma_constant hp P ht) A hA

end Flow
end CentroAffine
