module

public import ChaosF.Section3.Proofs.ForestTwoSum
public import ChaosF.Section9.LongDefs

/-! # Counting the possible data of a long forest (L10994–11013)

The catalogue and the set of auxiliary velocities are each single lists.
Use the cardinality and factorial estimates of Section 3.
-/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open S3

noncomputable def lngA_ftypes {α : Type} (Γ : Finset α) (V : Finset Pos) (m₀ : ℕ)
    (k γ F : ℝ) (ok : Finset α → Prop) : Finset (Finset α × Finset Pos × ℕ × ℕ) :=
  ((Γ.powerset.filter (fun σ => (σ.card : ℝ) ≤ F)) ×ˢ
    (V.powerset.filter (fun W => (W.card : ℝ) ≤ γ * k)) ×ˢ
    (range (⌊γ * k⌋₊ + 1) ×ˢ range (⌊k⌋₊ + 1))).filter
      (fun ty => k / 2 - γ * k ≤ (ty.2.2.2 : ℝ) * (m₀ : ℝ) ∧ ok ty.1)

lemma lngA_ftypes_card {α : Type} (Γ : Finset α) (V : Finset Pos) (N m m₀ : ℕ)
    (hN : 2 ≤ N) (k γ F : ℝ) (hk : 0 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hF : 0 ≤ F) (hFk : F * Real.log (fo2_c N m) ≤ k)
    (hΓ : Γ.card ≤ (2*N)^(14*m+35)) (hV : V.card ≤ (2*N)^(14*m+35)) (ok : Finset α → Prop) :
    ((lngA_ftypes Γ V m₀ k γ F ok).card : ℝ) ≤
      Real.exp k * Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k) := by
  unfold lngA_ftypes
  refine le_trans (Nat.cast_le.2 (Finset.card_filter_le _ _)) ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_product]
  push_cast
  rw [Finset.card_range, Finset.card_range]
  have hA : ((Γ.powerset.filter (fun σ => (σ.card : ℝ) ≤ F)).card : ℝ) ≤ Real.exp k :=
    (fo2_filter_card Γ N m hN hΓ F hF).trans (Real.exp_le_exp.2 hFk)
  have hB : ((V.powerset.filter (fun W => (W.card : ℝ) ≤ γ * k)).card : ℝ) ≤
      Real.exp (γ * k * Real.log (fo2_c N m)) :=
    fo2_filter_card _ N m hN hV _ (mul_nonneg hγ0 hk)
  have hk1 : (k : ℝ) + 1 ≤ Real.exp k := Real.add_one_le_exp k
  have hr : ((⌊γ * k⌋₊ : ℝ)) ≤ k := by
    have := Nat.floor_le (mul_nonneg hγ0 hk)
    nlinarith
  have hn : ((⌊k⌋₊ : ℝ)) ≤ k := Nat.floor_le hk
  have hC : (((⌊γ * k⌋₊ + 1 : ℕ) : ℝ)) * (((⌊k⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.exp (2 * k) := by
    push_cast
    have h1 : (⌊γ * k⌋₊ : ℝ) + 1 ≤ Real.exp k := by linarith
    have h2 : (⌊k⌋₊ : ℝ) + 1 ≤ Real.exp k := by linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (Real.exp_pos k).le
    rw [two_mul, Real.exp_add]; exact h3
  have hpos : (0 : ℝ) ≤ Real.exp (γ * k * Real.log (fo2_c N m)) := (Real.exp_pos _).le
  calc ((Γ.powerset.filter (fun σ => (σ.card : ℝ) ≤ F)).card : ℝ) *
        (((V.powerset.filter (fun W => (W.card : ℝ) ≤ γ * k)).card : ℝ) *
          ((⌊γ * k⌋₊ + 1 : ℕ) * (⌊k⌋₊ + 1 : ℕ)))
      ≤ Real.exp k * (Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k)) := by
        apply mul_le_mul hA _ (by positivity) (Real.exp_pos k).le
        apply mul_le_mul hB _ (by positivity) hpos
        simpa using hC
    _ = Real.exp k * Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k) := by ring

noncomputable def lngA_fev {N : ℕ} (m₀ : ℕ) (E : ∀ s : ℕ, Set (Pos × (Fin (s + 1) → Phase)))
    (W : Finset Pos) (r n : ℕ) (Z : Config N) : Prop :=
  ∃ R : Finset (Fin N), R.card = r ∧ ∃ T : Fin n → Finset (Fin N),
    (∀ i, Disjoint R (T i)) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    ∀ i, ∃ s < m₀, ∃ t : Fin (s + 1) → Fin N, Function.Injective t ∧
      Set.range t = (T i : Set (Fin N)) ∧
      ∃ v : Pos, (v, fun a => Z (t a)) ∈ E s ∧
        ((∃ a, v = (W.equivFin.symm a).1) ∨ (∃ j ∈ R, v = (Z j).2) ∨ ∃ i' < i, ∃ j ∈ T i', v = (Z j).2)

lemma lngA_fev_bound (μ₁ : Measure Phase) [IsProbabilityMeasure μ₁] (N m₀ : ℕ)
    (E : ∀ s : ℕ, Set (Pos × (Fin (s + 1) → Phase))) (hE : ∀ s, MeasurableSet (E s))
    (W : Finset Pos) (r n : ℕ)
    (hN : 2 ≤ N) (c γk : ℝ) (hc : 0 < c) (hγk : 0 ≤ γk) (hA : (W.card : ℝ) ≤ γk) (hr : (r : ℝ) ≤ γk)
    (b : ℕ → ℝ≥0∞)
    (hb : ∀ s < m₀, ∀ v : Pos, Measure.pi (fun _ : Fin (s + 1) => μ₁)
      {y | (v, y) ∈ E s} ≤ b s)
    (hQ : ∑ s ∈ range m₀, (N : ℝ≥0∞) ^ (s + 1) * b s ≤ ENNReal.ofReal (sc (-c) N)) :
    Measure.pi (fun _ : Fin N => μ₁) {Z | lngA_fev (N := N) m₀ E W r n Z} ≤
      ENNReal.ofReal (Real.exp (γk * logScale N + 2 * γk + n * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
  have hfc := fc_count μ₁ N m₀ W.card r n (fun z : Phase => z.2) measurable_snd
    (fun a => (W.equivFin.symm a).1) E hE b hb (ENNReal.ofReal (sc (-c) N)) hQ
  have hs0 : 0 ≤ sc (-c) N := fo2_sc_nonneg _ _
  have hfact0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hfactT : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hN0' : (0 : ℝ) ≤ (N : ℝ) ^ r := by positivity
  have hx0' : (0 : ℝ) ≤ (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n := by positivity
  have hY : (N : ℝ≥0∞) ^ r * ((W.card + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n *
      (ENNReal.ofReal (sc (-c) N)) ^ n =
      ENNReal.ofReal ((N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hN0' hx0'), ENNReal.ofReal_mul hN0',
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_pow hs0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have h2 : (n.factorial : ℝ≥0∞) * Measure.pi (fun _ : Fin N => μ₁)
      {Z | lngA_fev (N := N) m₀ E W r n Z} ≤
      ENNReal.ofReal ((N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) :=
    hfc.trans hY.le
  have hF : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hYnn : (0 : ℝ) ≤ (N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n :=
    mul_nonneg (mul_nonneg hN0' hx0') (pow_nonneg hs0 _)
  have hmu : Measure.pi (fun _ : Fin N => μ₁) {Z | lngA_fev (N := N) m₀ E W r n Z} ≤
      ENNReal.ofReal (((N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) /
        (n.factorial : ℝ)) := by
    calc Measure.pi (fun _ : Fin N => μ₁) {Z | lngA_fev (N := N) m₀ E W r n Z}
        = (n.factorial : ℝ≥0∞)⁻¹ * ((n.factorial : ℝ≥0∞) *
            Measure.pi (fun _ : Fin N => μ₁) {Z | lngA_fev (N := N) m₀ E W r n Z}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hfact0 hfactT, one_mul]
      _ ≤ (n.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((N : ℝ) ^ r *
            (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) := by gcongr
      _ = ENNReal.ofReal (((N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) /
            (n.factorial : ℝ)) := by
          rw [show (n.factorial : ℝ≥0∞) = ENNReal.ofReal (n.factorial : ℝ) from
              (ENNReal.ofReal_natCast _).symm, ← ENNReal.ofReal_inv_of_pos hF,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hF.le), div_eq_inv_mul]
  exact hmu.trans (ENNReal.ofReal_le_ofReal (fo2_real_bound N m₀ r n W.card (-c) c γk hN hc rfl hγk hA hr))

end ChaosF.Proofs
