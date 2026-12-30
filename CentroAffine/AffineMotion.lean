import CentroAffine.Curve

/-! # The support equation in the affine parametrization

We use the lift of the outer normal angle as the circle coordinate.
Surjectivity of the lift lets us take the normal component of (3.2)
in any prescribed direction.
-/

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open UnifiedFlow.Polar (Body)
open CurvatureImageIterations (IsOriginSymmetric)
open GaussFlow.Circle (u)
namespace CentroAffine
open CentroAffine.Geometry (Direction Space)
open CentroAffine.Curve

set_option maxHeartbeats 1300000

structure AffineMotion (p T : ℝ) (K : ℝ → Body 1) (Θ : Family) : Prop where
  symmetric : ∀ t < T, IsOriginSymmetric (K t).K
  smooth : ∀ t < T, ∀ x, ContDiffAt ℝ ∞ (angular K).uncurry (t,x)
  onto : ∀ t < T, Function.Surjective (Θ t)
  velocity : ∀ t < T, ∀ x, HasDerivAt (fun v => γ (angular K v) (Θ v x))
    (factor p (angular K t) (Θ t x) • normal (angular K t) (Θ t x)) t

variable {ι : Type*} {p T t : ℝ} {K : ℝ → Body 1} {X : ℝ → ι → Space}
    {ν : ℝ → ι → Direction} {Θ : Family}

/-- The two parametrizations have the same image at every time. -/
theorem CurveMotion.affine (F : CurveMotion p T K X ν) :
    ∃ Θ, AffineMotion p T K Θ ∧ ∀ t < T,
      range (fun x => γ (angular K t) (Θ t x)) = range (X t) := by
  obtain ⟨Θ,Ψ,_,h⟩ := F.affine_parametrization (show T-1 < T by linarith)
  refine ⟨Θ,⟨F.symmetric,fun _ ht => F.smooth_support ht,?_,?_⟩,?_⟩
  · intro t ht
    exact (h t ht).2.2.2.1.surjective
  · intro t ht
    exact (h t ht).2.2.2.2.2.2
  · intro t ht
    exact (h t ht).2.2.2.2.2.1

theorem AffineMotion.planar (F : AffineMotion p T K Θ) (ht : t < T) : Planar (angular K t) :=
  ⟨K t,F.symmetric t ht,rfl⟩

/-- Lemma 2.1 for (3.2), as observed on p. 1193. -/
theorem AffineMotion.support_deriv (F : AffineMotion p T K Θ) (ht : t < T) (x : ℝ) :
    HasDerivAt (fun v => angular K v x) (-speed p (angular K t) x) t := by
  obtain ⟨i,hi⟩ := F.onto t ht x
  let Y := fun v => γ (angular K v) (Θ v i)
  have he (v : ℝ) : Y v = (K v).X (u (Θ v i)) := γ_X _ _
  have hs : DifferentiableAt ℝ (fun v => angular K v x) t :=
    ((F.smooth t ht x).differentiableAt (by simp)).comp t (f := fun v => (v,x))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hm : IsLocalMin (fun v => angular K v x - ⟪Y v,(u x).val⟫) t := by
    change ∀ᶠ v in 𝓝 t, angular K t x - ⟪Y t,(u x).val⟫ ≤ angular K v x - ⟪Y v,(u x).val⟫
    apply Eventually.of_forall
    intro v
    rw [he t,hi,Body.X_normal,show angular K t x = (K t).h (u x) from rfl,sub_self,
      sub_nonneg,he v]
    exact ConvexBody.inner_le_innerSupportFun _
      (frontier_subset_closure ((K v).smooth.isC2Plus.gradient_innerSupportFun_mem_frontier _)
        |> (K v).K.isClosed.closure_subset)
  have h := (F.velocity t ht i).inner ℝ (hasDerivAt_const t (u x).val)
  rw [hi,inner_zero_right,zero_add,normal_component (F.planar ht).oval] at h
  exact hs.hasDerivAt.congr_deriv (sub_eq_zero.mp
    (hm.hasDerivAt_eq_zero (hs.hasDerivAt.fun_sub h)))

theorem AffineMotion.flow (F : AffineMotion p T K Θ) : Flow p T (angular K) :=
  ⟨F.smooth,fun _ ht => (F.planar ht).oval,fun _ ht => F.support_deriv ht⟩

end CentroAffine
