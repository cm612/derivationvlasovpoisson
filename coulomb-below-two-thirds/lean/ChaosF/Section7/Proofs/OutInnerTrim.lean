module

public import ChaosF.Section4.Proofs.InlB
public import ChaosF.Section4.Proofs.MissSum

/-! Joint trimming by product tests and missed-source rows. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset Classical

private lemma out_inner_bad {ι : Type} (S : Finset ι) (f : Bool → ι → ℝ) {M p c : ℝ}
    (hc : 0 < c) (hf : ∀ b i, 0 ≤ f b i) (hs : ∀ b, ∑ i ∈ S, f b i ≤ M * p * c) :
    ((S.filter fun i => ∃ b, c < f b i).card : ℝ) ≤ (2 * M) * p := by
  let D := S.filter fun i => ∃ b, c < f b i
  have h : (D.card : ℝ) * c ≤ ∑ i ∈ S, ∑ b : Bool, f b i := by
    calc
      _ = ∑ _i ∈ D, c := by simp
      _ ≤ ∑ i ∈ D, ∑ b : Bool, f b i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨b, hb⟩ := (mem_filter.mp hi).2
        exact hb.le.trans (single_le_sum (fun b _ => hf b i) (mem_univ b))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ =>
        sum_nonneg fun b _ => hf b i)
  rw [sum_comm, Fintype.sum_bool] at h
  apply le_of_mul_le_mul_right _ hc
  linear_combination h + hs true + hs false

theorem out_inner_trim {N : ℕ} (hN : 2 ≤ N) (I : Step N) (E : Env) (χ : ℝ → ℝ)
    (_hχ : RadialCutoff χ) {pad Cf cf : ℝ} (_hE : E.Good pad Cf cf) (ht : I.InTime E.T)
    (hI : I.Inner) (Z : ℝ → Config N) (hZ : E.Solution Z) (S : Finset (Fin N))
    (δ Λ Λ' M : ℝ) (m₁ : ℕ) (hS : I.IsContactList E Z δ Λ m₁ S)
    (hp : likelihoodScale N ≤ I.P) (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (hM : 0 ≤ M)
    (hFast : ∀ u ∈ Icc I.a I.b,
      ∑ i ∈ univ.filter (fun i => logScale N ^ 2 / 2 ≤ ‖(Z u i).2‖), (1 + ‖(Z u i).2‖) ≤
        Λ' * likelihoodScale N)
    (hMiss : ∀ back, ∑ i ∈ S, I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i ≤
      M * (I.h * I.P * (charge N / I.d ^ 2 + I.h)))
    (D : Finset (Fin N)) (hD : (D.card : ℝ) ≤ 4 * Λ' * I.P) :
    ∃ S' ⊆ S, Disjoint S' D ∧
      I.IsContactList E Z δ (3 * ((1 + logScale N ^ 2) * (Λ + (m₁ : ℝ) * (4 * Λ' + 2 * M)) + Λ')) m₁ S' ∧
      ∀ back, ∀ i ∈ S', I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i ≤
        I.h * (charge N / I.d ^ 2 + I.h) := by
  obtain ⟨hh, _, hd, _, _⟩ := miss_step_scales I hN (Or.inl hI)
  let K := outForce χ E.ζ (E.ε N) I.d
  let c := I.h * (charge N / I.d ^ 2 + I.h)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hc : 0 < c := mul_pos hh (add_pos_of_nonneg_of_pos (by positivity) hh)
  have hf (b : Bool) (i : Fin N) : 0 ≤ I.miss E Z K b S i := by
    unfold Step.miss
    exact sum_nonneg fun _ _ => intervalIntegral.integral_nonneg ht.order
      (fun _ _ => mul_nonneg hq (norm_nonneg _))
  let Bad := S.filter fun i => ∃ b, c < I.miss E Z K b S i
  have hbad : (Bad.card : ℝ) ≤ (2 * M) * I.P :=
    out_inner_bad S (fun b i => I.miss E Z K b S i) hc hf
      (fun b => (hMiss b).trans_eq (by dsimp [c]; ring))
  have hcard : ((D ∪ Bad).card : ℝ) ≤ (4 * Λ' + 2 * M) * I.P := by
    calc
      _ ≤ (D.card : ℝ) + Bad.card := by exact_mod_cast card_union_le D Bad
      _ ≤ _ := (add_le_add hD hbad).trans_eq (by ring)
  obtain ⟨S', hsub, hdisj, hcontact⟩ := contact_list_remove_weight I E Z hZ ht hh hd
    δ Λ Λ' (4 * Λ' + 2 * M) hΛ hΛ' (by positivity) m₁ S (D ∪ Bad) hS hcard hp hFast
  refine ⟨S', hsub, hdisj.mono_right (subset_union_left), hcontact, ?_⟩
  intro back i hi
  apply le_of_not_gt
  intro hb
  have hbad' : i ∈ Bad := mem_filter.mpr ⟨hsub hi, ⟨back, hb⟩⟩
  exact disjoint_left.mp hdisj hi (mem_union_right D hbad')

end ChaosF.Proofs
