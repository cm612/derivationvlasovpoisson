module

public import RieszChaos.ProofsB.VariantSub.JointPicardFamily

/-! # The physical Picard limit depends only on the initial phase density -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter CoulombCutoff
open scoped NNReal

theorem variant_picard_fiber_uniqueness {ell k : ℕ} {T R a r : ℝ} {χ : ℝ → ℝ}
    {s : Set (ParameterSpace ell)} {s' : Set (ParameterSpace k)}
    {g : ParameterSpace ell → Phase → ℝ} {g' : ParameterSpace k → Phase → ℝ}
    (F : VariantPicardFamily ell T R a r χ s g)
    (H : VariantPicardFamily k T R a r χ s' g')
    {p : ParameterSpace ell} {q : ParameterSpace k} (hp : p ∈ s) (hq : q ∈ s')
    (h : g p=g' q) (hR : 0 ≤ R) : F.inverse p=H.inverse q := by
  let K : NNReal := ⟨R,hR⟩
  have hLip n : ∀ t,LipschitzWith K (variantRieszField a r χ (F.f n p) t) := by
    intro t
    apply lipschitzWith_of_nnNorm_fderiv_le ((F.force_reg n p hp t).differentiable one_ne_zero)
    intro x
    change ((‖fderiv ℝ (variantRieszField a r χ (F.f n p) t) x‖₊ : NNReal) : ℝ) ≤ R
    rw [coe_nnNorm]
    exact (F.force_cap n p hp t x).2
  have hΦ (n : ℕ) (hn : F.f n p=H.f n q) : F.φ n p=H.φ n q :=
    timedepFlow_unique (lipschitzWith_vlasovField (hLip n)) (F.flow n p hp)
      (by have hH := H.flow n q hq; rw [←hn] at hH; exact hH)
  have hf (n : ℕ) : F.f n p=H.f n q := by
    induction n with
    | zero =>
      funext t z
      rw [F.initial p hp,H.initial q hq,h]
    | succ n ih =>
      funext t z
      rw [F.next n p hp,H.next n q hq,hΦ n ih,h]
  funext t z
  have hF := F.uniform_inverse.tendsto_at (⟨p,hp⟩,t,z)
  have hH := H.uniform_inverse.tendsto_at (⟨q,hq⟩,t,z)
  have he : (fun n=>F.φ n p 0 (clampLE T t) z)=(fun n=>H.φ n q 0 (clampLE T t) z) :=
    funext fun n=>congrFun (congrFun (congrFun (hΦ n (hf n)) 0) (clampLE T t)) z
  change Tendsto (fun n=>F.φ n p 0 (clampLE T t) z) atTop _ at hF
  rw [he] at hF
  exact tendsto_nhds_unique hF hH

end RieszChaos.ProofsB
