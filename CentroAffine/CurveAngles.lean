import CentroAffine.CurveODE

/-! # Time-dependent diffeomorphisms of the circle

The time maps are represented by lifts which commute with translation
by 2π. Uniqueness on overlaps yields a single family for all t < T.
-/

noncomputable section
open Real Set Filter Topology TauCeti
open scoped ContDiff NNReal
namespace CentroAffine.Curve
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {p a b t T r₀ : ℝ} {s : Family} {v : Family}

namespace Extension
variable (A : Extension v a b)

def Φ := timeDependentFlow A.V A.lip

theorem agree (B : Extension v (min r₀ t) (max r₀ t))
    (hr : r₀ ∈ Icc a b) (ht : t ∈ Icc a b) (x : ℝ) :
    B.Φ r₀ t x = A.Φ r₀ t x := by
  have he : EqOn (fun u => B.Φ r₀ u x) (fun u => A.Φ r₀ u x) (uIcc r₀ t) := by
    refine (show IsPreconnected (uIcc r₀ t) from isPreconnected_Icc).ode_eqOn
      (V := A.V.uncurry) (fun _ _ => ⟨A.K,univ,univ_mem,fun τ =>
        (lipschitzWith_of_lipschitzWith_timeDependentSuspension A.V A.lip τ).lipschitzOnWith⟩)
      left_mem_uIcc (by simp [Φ]) ?_ ?_
    · intro u hu
      have ha : u ∈ Icc a b := uIcc_subset_Icc hr ht hu
      exact ((hasDerivAt_timeDependentFlow B.V B.lip r₀ u x).congr_deriv
        ((B.agrees u hu _).trans (A.agrees u ha _).symm)).hasDerivWithinAt
    · exact fun u _ => (hasDerivAt_timeDependentFlow A.V A.lip r₀ u x).hasDerivWithinAt
  exact he right_mem_uIcc

theorem smooth_Φ (r₀ : ℝ) : ContDiff ℝ ∞ (A.Φ r₀).uncurry :=
  (contDiff_timeDependentFlow A.lip A.smooth).comp (f := fun z : ℝ × ℝ => ((r₀,z.1),z.2))
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)

end Extension

variable (F : Flow p T s)

/-- The angle at time t of the point labeled by its normal angle at r₀. -/
def angles (F : Flow p T s) (r₀ t : ℝ) : Profile :=
  if h : r₀ < T ∧ t < T then
    (Classical.choice (extension F (min r₀ t) (max_lt h.1 h.2))).Φ r₀ t
  else id

theorem angles_agree (A : Extension (drift p s) a b) (hb : b < T)
    (hr : r₀ ∈ Icc a b) (ht : t ∈ Icc a b) : angles F r₀ t = A.Φ r₀ t := by
  rw [angles,dite_eq_left (And.intro (hr.2.trans_lt hb) (ht.2.trans_lt hb))]
  exact funext (A.agree _ hr ht)

theorem angles_self (hr : r₀ < T) (x : ℝ) : angles F r₀ r₀ x = x := by
  simp [angles,hr,Extension.Φ]

theorem angles_inverse (hr : r₀ < T) (ht : t < T) (x : ℝ) :
    angles F t r₀ (angles F r₀ t x) = x := by
  obtain ⟨A⟩ := extension F (min r₀ t) (max_lt hr ht)
  have h₀ : r₀ ∈ Icc (min r₀ t) (max r₀ t) := left_mem_uIcc
  have h₁ : t ∈ Icc (min r₀ t) (max r₀ t) := right_mem_uIcc
  rw [angles_agree F A (max_lt hr ht) h₁ h₀,angles_agree F A (max_lt hr ht) h₀ h₁]
  exact leftInverse_timeDependentFlow A.V A.lip r₀ t x

theorem angles_periodic (hr : r₀ < T) (ht : t < T) (x : ℝ) :
    angles F r₀ t (x+2*π) = angles F r₀ t x+2*π := by
  obtain ⟨A⟩ := extension F (min r₀ t) (max_lt hr ht)
  have h₀ : r₀ ∈ Icc (min r₀ t) (max r₀ t) := left_mem_uIcc
  have h₁ : t ∈ Icc (min r₀ t) (max r₀ t) := right_mem_uIcc
  rw [angles_agree F A (max_lt hr ht) h₀ h₁]
  exact timeDependentFlow_add_const A.V A.lip A.periodic r₀ t x

private theorem on_neighborhood (hr : r₀ < T) (ht : t < T) :
    ∃ a b, ∃ A : Extension (drift p s) a b, t ∈ Icc a b ∧
      ∀ᶠ u in 𝓝 t, angles F r₀ u = A.Φ r₀ u := by
  obtain ⟨β,hβ,hT⟩ := exists_between (max_lt hr ht)
  let α := min r₀ t - 1
  obtain ⟨A⟩ := extension F α hT
  have hr' : r₀ ∈ Icc α β := ⟨by unfold α; linarith [min_le_left r₀ t],
    (le_max_left _ _).trans hβ.le⟩
  have ht' : t ∈ Ioo α β := ⟨by unfold α; linarith [min_le_right r₀ t],
    (le_max_right _ _).trans_lt hβ⟩
  refine ⟨α,β,A,Ioo_subset_Icc_self ht',?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht'] with u hu
  exact angles_agree F A hT hr' (Ioo_subset_Icc_self hu)

theorem angles_smooth (hr : r₀ < T) (ht : t < T) (x : ℝ) :
    ContDiffAt ℝ ∞ (angles F r₀).uncurry (t,x) := by
  obtain ⟨a,b,A,_,he⟩ := on_neighborhood F hr ht
  apply (A.smooth_Φ r₀).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst (p := (t,x))).eventually he] with z hz
  exact congrFun hz z.2

theorem angles_deriv (hr : r₀ < T) (ht : t < T) (x : ℝ) :
    HasDerivAt (fun v => angles F r₀ v x) (angleRate p (s t) (angles F r₀ t x)) t := by
  obtain ⟨a,b,A,h,he⟩ := on_neighborhood F hr ht
  have hd := hasDerivAt_timeDependentFlow A.V A.lip r₀ t x
  apply (hd.congr_of_eventuallyEq
    (show (fun v => angles F r₀ v x) =ᶠ[𝓝 t] _ from he.mono
      fun _ hh => congrFun hh x)).congr_deriv
  rw [he.self_of_nhds]
  exact A.agrees t h _

end CentroAffine.Curve
