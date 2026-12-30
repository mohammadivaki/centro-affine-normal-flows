import CentroAffine.EvolutionAngle
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.ODE.ExistUnique

/-! # The angular change of variables on compact time intervals

The time cutoff is confined to the open interval of existence.
Periodicity bounds the derivative of the extended velocity. The flow
on the real line then commutes with translation by a full period.
-/

noncomputable section
open Real Set Filter Topology TauCeti
open scoped ContDiff NNReal
namespace CentroAffine.Curve
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {p a b t T : ℝ} {s : Family}

def drift (p : ℝ) (s : Family) (t : ℝ) := angleRate p (s t)

theorem drift_smooth (F : Flow p T s) (ht : t < T) (x : ℝ) :
    ContDiffAt ℝ ∞ (drift p s).uncurry (t,x) := by
  have hh := F.oval t ht
  have hs := F.smooth t ht x
  have hr := smooth_r s t x hs
  have hd := hr.rpow_const_of_ne (p := 2/3) (hh.radius x).ne'
  let g (v y : ℝ) := sigma (s v) y ^ (1-3*p/(p+2))
  have hg : ContDiffAt ℝ ∞ g.uncurry (t,x) :=
    (hs.mul (hr.rpow_const_of_ne (p := 1/3) (hh.radius x).ne')).rpow_const_of_ne
      (p := 1-3*p/(p+2)) (hh.sigma_pos x).ne'
  exact ((smooth_deriv g t x hg).div hd (hh.ds_pos x).ne').div hd (hh.ds_pos x).ne'

theorem drift_periodic (F : Flow p T s) (ht : t < T) :
    Function.Periodic (drift p s t) (2*π) := by
  have hh := F.oval t ht
  have hg : Function.Periodic (fun y => sigma (s t) y ^ (1-3*p/(p+2))) π :=
    fun y => by simp only [hh.sigma_periodic y]
  refine period_two (fun x => ?_)
  simp only [drift,angleRate,hh.dAff_periodic hg x,hh.ds_periodic x]

private theorem periodic_fderiv {v : Family} (hv : ContDiff ℝ ∞ v.uncurry)
    (hp : ∀ τ, Function.Periodic (v τ) (2*π)) (t : ℝ) :
    Function.Periodic (fun x => fderiv ℝ v.uncurry (t,x)) (2*π) := by
  intro x
  let c : ℝ × ℝ := (0,2*π)
  have he : v.uncurry ∘ (fun z => id z + c) = v.uncurry := by
    funext z
    change v (z.1+0) (z.2+2*π) = v z.1 z.2
    rw [add_zero,hp _ _]
  have h := (hv.differentiable (by simp) ((t,x)+c)).hasFDerivAt.comp (t,x)
    ((hasFDerivAt_id (𝕜 := ℝ) (t,x)).add_const c)
  rw [he] at h
  have hc : (t,x) + c = (t,x+2*π) := by ext <;> simp [c]
  rw [hc] at h
  exact h.fderiv.symm

private theorem lip_periodic {v : Family} {D : Set ℝ} (hc : IsCompact D)
    (hv : ContDiff ℝ ∞ v.uncurry) (hp : ∀ τ, Function.Periodic (v τ) (2*π))
    (hs : tsupport v.uncurry ⊆ D ×ˢ univ) :
    ∃ K : ℝ≥0, LipschitzWith K (timeDependentSuspension v) := by
  obtain ⟨C,hC⟩ := (hc.prod (isCompact_Icc (a := 0) (b := 2*π))).exists_bound_of_continuousOn
    (hv.continuous_fderiv (by simp)).continuousOn
  refine ⟨C.toNNReal,lipschitzWith_timeDependentSuspension
    (lipschitzWith_of_nnNorm_fderiv_le (hv.differentiable (by simp)) ?_)⟩
  rintro ⟨t,x⟩
  change ‖fderiv ℝ v.uncurry (t,x)‖₊ ≤ C.toNNReal
  by_cases ht : t ∈ D
  · obtain ⟨y,hy,he⟩ := (periodic_fderiv hv hp t).exists_mem_Ico (by positivity) x 0
    rw [zero_add] at hy
    rw [he,← NNReal.coe_le_coe, Real.coe_toNNReal']
    exact (hC (t,y) ⟨ht,hy.1,hy.2.le⟩).trans (le_max_left _ _)
  · have hh : (t,x) ∉ tsupport v.uncurry := fun hm => ht (hs hm).1
    rw [(notMem_tsupport_iff_eventuallyEq.mp hh).fderiv_eq]
    simp

structure Extension (v : Family) (a b : ℝ) where
  V : Family
  K : ℝ≥0
  lip : LipschitzWith K (timeDependentSuspension V)
  smooth : ContDiff ℝ ∞ V.uncurry
  periodic : ∀ t, Function.Periodic (V t) (2*π)
  agrees : ∀ t ∈ Icc a b, ∀ x, V t x = v t x

theorem extension (F : Flow p T s) (a : ℝ) (hb : b < T) :
    Nonempty (Extension (drift p s) a b) := by
  have hsub : Icc a b ⊆ Iio T := fun _ h => h.2.trans_lt hb
  obtain ⟨ψ,hψ,_,h₁,hc,hψU⟩ :=
    isCompact_Icc.exists_contDiff_cutoff_eventuallyEq_one isOpen_Iio hsub
  let V : Family := fun t x => ψ t * drift p s t x
  have hU : tsupport (fun z : ℝ × ℝ => ψ z.1) ⊆ Iio T ×ˢ univ :=
    (tsupport_comp_subset_preimage ψ continuous_fst).trans fun _ hx => ⟨hψU hx, mem_univ _⟩
  have hs : ContDiffOn ℝ ∞ (drift p s).uncurry (Iio T ×ˢ univ) :=
    fun z hz => (drift_smooth F hz.1 z.2).contDiffWithinAt
  have hv : ContDiff ℝ ∞ V.uncurry := hs.contDiff_smul_of_tsupport_subset
    (isOpen_Iio.prod isOpen_univ) (hψ.comp contDiff_fst).contDiffOn hU
  have hper (t) : Function.Periodic (V t) (2*π) := by
    intro x
    by_cases ht : t < T
    · simp only [V,drift_periodic F ht x]
    · have hnot : t ∉ tsupport ψ := fun hm => ht (hψU hm)
      have hz : ψ t = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      simp only [V,hz,zero_mul]
  have hsup : tsupport V.uncurry ⊆ tsupport ψ ×ˢ univ := by
    refine closure_minimal ?_ ((isClosed_tsupport _).prod isClosed_univ)
    intro z hz
    refine ⟨subset_closure ?_,mem_univ _⟩
    exact fun h => hz (show ψ z.1 * drift p s z.1 z.2 = 0 by rw [h,zero_mul])
  obtain ⟨L,hL⟩ := lip_periodic hc.isCompact hv hper hsup
  refine ⟨⟨V,L,hL,hv,hper,?_⟩⟩
  intro t ht x
  change ψ t * drift p s t x = drift p s t x
  rw [(h₁ t ht).self_of_nhds,one_mul]

end CentroAffine.Curve
