module

public import ChaosF.Section7.Proofs.SignedIncrRowDensity
public import ChaosF.Section7.Proofs.SignedIncrGateSuffix
public import ChaosF.Section7.Proofs.SignedIncrQBound
public import ChaosF.Section6.Proofs.PriceSelected

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

theorem signed_restore_bw_suffix_le {F : Pred} {N : ℕ} (L : Restart N) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (hR : 0 < scRf N) (i j : Fin N) :
    F.Bw L.I.a Zh (Icc L.I.b L.T') i j ≤ F.Bw L.I.a Zh (Icc F.α F.θ) i j := by
  have hi := guard_B_int L.I.a Zh P Bs T pad Cf cf h i j hR
  unfold Pred.Bw
  apply mul_le_mul_of_nonneg_left _ (by unfold charge scTau powScale; positivity)
  exact setIntegral_mono_set hi (ae_of_all _ fun _ => by positivity)
    (ae_of_all _ fun _ hu => signed_suffix_subset hL hu)

/-- A positive gate gives the simultaneous two-row bound on the
unshifted data used by every conditional spatial probe. -/
theorem signed_restore_probe_row_sum {F : Pred} {N : ℕ} (L : Restart N) (Zh : Config N)
    (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok) {ΛL : ℝ} (hL : L.Ok F ΛL)
    (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S) (i j : Fin N) (hi : i∈S) (hj : j∈S)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (hR : 0< scRf N) (hτ : 0< scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (hm : 0 < F.mult L.I.a (shift Zh ξ) i j) :
    (∑ k∈(Finset.univ.erase i).erase j,
      (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤
      (250000/gz 2 N)*Λ := by
  have hm' : 0 < F.mult L.I.a (shift Zh ξ) j i := by rwa [cap_mult_symm]
  have h₁ := signed_incr_coarse_row_sum L.I.a Zh ξ P Bs T pad Cf cf A Λ h hP
    S hS i j hi hexp hξ hR hτ hf hy hu hm
  have h₂ := signed_incr_coarse_row_sum L.I.a Zh ξ P Bs T pad Cf cf A Λ h hP
    S hS j i hj hexp hξ hR hτ hf hy hu hm'
  rw [show (Finset.univ.erase j).erase i=(Finset.univ.erase i).erase j by
    ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact and_comm] at h₂
  rw [Finset.sum_add_distrib]
  exact (add_le_add
    ((Finset.sum_le_sum fun k _ => signed_restore_bw_suffix_le L Zh P Bs T pad Cf cf h hL hR i k).trans h₁)
    ((Finset.sum_le_sum fun k _ => signed_restore_bw_suffix_le L Zh P Bs T pad Cf cf h hL hR j k).trans h₂)).trans_eq (by ring)

/-- The total shift budget is at most the clipped launch impulse times
the complete coarse suffix row. -/
theorem signed_restore_dpair_row {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (e : Fin n) :
    let i := (M e).1
    let j := (M e).2
    dpair F L χ Zh M e ≤ 2*(scTau N*T0 L)*
      (∑ k ∈ (Finset.univ.erase i).erase j,
        (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) := by
  let i := (M e).1
  let j := (M e).2
  let J := Icc L.I.b L.T'
  have hT : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hJ k : ‖Jhat F L χ Zh k‖ ≤ T0 L :=
    (signed_rproj_norm _ hT _).trans_le (min_le_left _ _)
  have hd (a b : Fin N) : dprime F L χ Zh a b ≤
      (2*(scTau N*T0 L))*(∑ k ∈ (Finset.univ.erase a).erase b,F.Bw L.I.a Zh J a k) := by
    unfold dprime
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun k => F.Bw L.I.a Zh J a k*(T0 L+T0 L)) (fun k _ => ?_)) hτ).trans_eq ?_
    · exact mul_le_mul (min_le_right _ _) (add_le_add (hJ a) (hJ k))
        (by positivity) (matching_Bw_nonneg _ _ _ _ _ _)
    rw [←Finset.sum_mul]
    ring
  change dprime F L χ Zh i j+dprime F L χ Zh j i ≤ _
  have he : (Finset.univ.erase j).erase i=(Finset.univ.erase i).erase j := by
    ext k; simp only [Finset.mem_erase,Finset.mem_univ,and_true]; exact and_comm
  refine (add_le_add (hd i j) (hd j i)).trans_eq ?_
  rw [he,Finset.sum_add_distrib,mul_add]

end ChaosF.S7
