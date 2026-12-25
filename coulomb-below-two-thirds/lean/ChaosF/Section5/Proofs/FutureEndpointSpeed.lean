module
public import ChaosF.Section5.Proofs.FutureVisitDom

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S3

/-- The endpoint sampled mark has bounded speed on the retained list.
For the transported forward endpoint use the square witness of the
same frozen source list. -/
theorem future_endpoint_speed {E : Env} {N : ℕ} (I : Step N) (Z : ℝ→Config N)
    (S₀ S : Finset (Fin N)) (hsub : S⊆S₀) (Λ : ℝ) (m₁ : ℕ)
    (hlist : I.IsList Z Λ m₁ S)
    (horder : I.a≤I.b) (hΛ : 0≤Λ*scH N)
    (back : Bool) (s : Fin N→ℝ)
    (hs : ∀ i∈S₀,∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖≤s i)
    (hsq : ∑ i∈S₀,s i^2≤Λ*scH N) :
    ∀ i∈S,‖(I.ref E Z back I.b i).2‖≤2*logScale N^2+Real.sqrt (Λ*scH N) := by
  intro i hi
  have hi₀ := hsub hi
  have hb : I.b∈Icc I.a I.b := ⟨horder,le_rfl⟩
  have hsi : 0≤s i := (norm_nonneg _).trans (hs i hi₀ I.b hb)
  have hsq' : s i^2≤Λ*scH N := (Finset.single_le_sum (f:=fun j=>s j^2) (fun j _=>sq_nonneg _) hi₀).trans hsq
  have hs' : s i≤Real.sqrt (Λ*scH N) := (Real.le_sqrt hsi hΛ).mpr hsq'
  have hdiff : ‖(Z I.b i).2-(I.ref E Z back I.b i).2‖≤s i :=
    (norm_snd_le (I.dev E Z back I.b i)).trans (hs i hi₀ I.b hb)
  have h0 := hlist.speed i hi I.b hb
  have ht := norm_sub_norm_le ((I.ref E Z back I.b i).2) ((Z I.b i).2)
  rw [norm_sub_rev] at ht
  linarith

/-- Absolute velocity changes by at most Cf times the elapsed lag,
on a padded reference trajectory. -/
theorem future_endpoint_abs_drift {E : Env} {pad Cf cf t₀ τ : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad) (hτ : 0≤τ)
    (hW : ∀ t∈Icc 0 τ,t₀+t∈paddedWindow E.T pad) (x : Phase) (t : ℝ) (ht : t∈Icc 0 τ) :
    ‖(ref E.φ t₀ t x).2-x.2‖≤Cf*τ := by
  let V := fun s=>(ref E.φ t₀ s x).2
  have hV (s : ℝ) (hs : s∈Icc 0 τ) : HasDerivWithinAt V (RepulsiveChaos.E E.f (t₀+s) (ref E.φ t₀ s x).1) (Icc 0 τ) s :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s
      (sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ s ht₀ (hW s hs) x)).hasDerivWithinAt
  have hF (s : ℝ) (hs : s∈Icc 0 τ) : ‖RepulsiveChaos.E E.f (t₀+s) (ref E.φ t₀ s x).1‖≤Cf :=
    vp_E_bound E.T pad Cf cf E.f hE.data (t₀+s) (hW s hs) _
  have h := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le hV hF ⟨le_rfl,hτ⟩ ht
  have hV0 : V 0=x.2 := by unfold V ref; rw [add_zero,hE.flow.self t₀ ht₀ x]
  rw [hV0,sub_zero,Real.norm_of_nonneg ht.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 hE.data.C_pos.le)

end ChaosF.Proofs
