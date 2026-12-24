module

public import ChaosF.Section3.Proofs.ForestSym
public import ChaosF.Section3.Proofs.ForestTwoCount

/-! # The measure of one type of the second forest estimate (`fo2_type_meas`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

lemma fo2_U_nonneg (N l : ℕ) : 0 ≤ fo2_U N l := by
  unfold fo2_U
  exact mul_nonneg (by positivity) (div_nonneg (fo2_sc_nonneg _ _) (by norm_num))

lemma fo2_pow_exp (N r : ℕ) (hN : 0 < N) : (N : ℝ) ^ r = Real.exp (r * Real.log N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  conv_lhs => rw [← Real.exp_log hN']
  rw [← Real.exp_nat_mul]

lemma fo2_sc_exp (e : ℝ) (N : ℕ) (hN : 0 < N) : sc e N = Real.exp (Real.log N * e) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sc; exact Real.rpow_def_of_pos hN' e

/-- The real estimate of one type: `N^r (A+r+nm₀)^n sc(e)^n / n! ≤ exp(γkL + 2γk + n(m₀+1-cL/2))`. -/
lemma fo2_real_bound (N m₀ r n A : ℕ) (e c γk : ℝ) (hN : 2 ≤ N) (hc : 0 < c) (he : e = -c)
    (hγk : 0 ≤ γk) (hA : (A : ℝ) ≤ γk) (hr : (r : ℝ) ≤ γk) :
    ((N : ℝ) ^ r * (((A + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc e N) ^ n) / (n.factorial : ℝ) ≤
      Real.exp (γk * logScale N + 2 * γk + n * (((m₀ : ℝ) + 1) - c * logScale N / 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : Real.log N ≤ logScale N := by
    rw [fo_logScale]; exact Real.log_le_log hN0 (by linarith)
  have hlN2 : logScale N / 2 ≤ Real.log N := by
    rw [fo_logScale, Real.log_mul (by norm_num) hN0.ne']
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
    linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ logScale N := by linarith
  have h1 : (N : ℝ) ^ r ≤ Real.exp (γk * logScale N) := by
    rw [fo2_pow_exp N r (by omega)]
    apply Real.exp_le_exp.2
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    exact mul_le_mul hr hlN hlog0 hγk
  have h2 : (((A + r + n * m₀ : ℕ)) : ℝ) ^ n / (n.factorial : ℝ) ≤
      Real.exp (((A + r + n * m₀ : ℕ)) : ℝ) :=
    Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) n
  have hx0 : 0 ≤ (((A + r + n * m₀ : ℕ)) : ℝ) ^ n / (n.factorial : ℝ) :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have h4 : (sc e N) ^ n ≤ Real.exp (n * (-(c * logScale N / 2))) := by
    rw [fo2_sc_exp e N (by omega), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    rw [he]
    nlinarith
  have hxb : (((A + r + n * m₀ : ℕ)) : ℝ) ≤ 2 * γk + n * ((m₀ : ℝ) + 1) := by
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hfin : Real.exp (γk * logScale N) * Real.exp (((A + r + n * m₀ : ℕ)) : ℝ) *
      Real.exp (n * (-(c * logScale N / 2))) ≤
      Real.exp (γk * logScale N + 2 * γk + n * (((m₀ : ℝ) + 1) - c * logScale N / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have hs0 : 0 ≤ sc e N := fo2_sc_nonneg _ _
  calc ((N : ℝ) ^ r * (((A + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc e N) ^ n) / (n.factorial : ℝ)
      = (N : ℝ) ^ r * ((((A + r + n * m₀ : ℕ)) : ℝ) ^ n / (n.factorial : ℝ)) * (sc e N) ^ n := by
        ring
    _ ≤ Real.exp (γk * logScale N) * Real.exp (((A + r + n * m₀ : ℕ)) : ℝ) *
          Real.exp (n * (-(c * logScale N / 2))) := by
        apply mul_le_mul (mul_le_mul h1 (h2) hx0 (Real.exp_pos _).le) h4
          (pow_nonneg hs0 _) (by positivity)
    _ ≤ _ := hfin

lemma fo2_fam_props (N m : ℕ) (K β k Λ : ℝ) (l : ℕ) (hk : 0 ≤ k) (hΛ : 0 ≤ Λ)
    (σ : Finset VisitTest) (h : σ ∈ fo2_fam N m K β k Λ l) :
    σ ⊆ fo_Gam N m EStar K (fo2_U N l) ∧ (σ.card : ℝ) ≤ forestListSize β N k EStar (fo2_U N l) Λ ∧
      (fo2_U N l ≤ (N : ℝ) ^ m ∨ σ = ∅) := by
  unfold fo2_fam at h
  split_ifs at h with hU
  · rw [Finset.mem_filter, Finset.mem_powerset] at h
    exact ⟨h.1, h.2, Or.inl hU⟩
  · rw [Finset.mem_singleton] at h
    subst h
    refine ⟨Finset.empty_subset _, ?_, Or.inr rfl⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    exact fo2_fls_nonneg β N k Λ EStar _ hk hΛ (fo2_U_nonneg N l)

/-- The bad event of a type is contained in the event of `fc_count`, with the enumeration of `W`. -/
lemma fo2_Ev_sub_fc (μ₁ : Measure Phase) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m₀ nl : ℕ)
    (K : ℝ) (σ : Fin nl → Finset VisitTest) (W : Finset Pos) (r n : ℕ) :
    {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl σ W r n Z} ⊆
      {Z : Config N | ∃ R : Finset (Fin N), R.card = r ∧ ∃ T : Fin n → Finset (Fin N),
        (∀ i, Disjoint R (T i)) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
        ∀ i, ∃ s < m₀, ∃ t : Fin (s + 1) → Fin N, Function.Injective t ∧
          Set.range t = (T i : Set (Fin N)) ∧
          ∃ v : Pos, (v, fun a => Z (t a)) ∈ fo2_E μ₁ φ t₀ N (K + 1) (fo2_ext σ) nl s ∧
            ((∃ a : Fin W.card, v = (W.equivFin.symm a).1) ∨ (∃ j ∈ R, v = (Z j).2) ∨
              ∃ i' < i, ∃ j ∈ T i', v = (Z j).2)} := by
  rintro Z ⟨R, hR, T, h1, h2, h3⟩
  refine ⟨R, hR, T, h1, h2, fun i => ?_⟩
  obtain ⟨s, hs, t, hi, hr, v, hv, hd⟩ := h3 i
  refine ⟨s, hs, t, hi, hr, v, hv, ?_⟩
  rcases hd with hW | hR' | hT'
  · exact Or.inl ⟨W.equivFin ⟨v, hW⟩, by simp⟩
  · exact Or.inr (Or.inl hR')
  · exact Or.inr (Or.inr hT')

/-- The measure of one type, by `fc_count`. -/
lemma fo2_type_meas (μ₁ : Measure Phase) [IsProbabilityMeasure μ₁] (φ : ℝ → ℝ → Phase → Phase)
    (t₀ : ℝ) (N m₀ nl : ℕ) (K : ℝ) (σ : Fin nl → Finset VisitTest) (W : Finset Pos) (r n : ℕ)
    (hN : 2 ≤ N) (c γk : ℝ) (hc : 0 < c) (hγk : 0 ≤ γk) (hA : (W.card : ℝ) ≤ γk) (hr : (r : ℝ) ≤ γk)
    (b : ℕ → ℝ≥0∞)
    (hb : ∀ s < m₀, ∀ v : Pos, Measure.pi (fun _ : Fin (s + 1) => μ₁)
      {y | (v, y) ∈ fo2_E μ₁ φ t₀ N (K + 1) (fo2_ext σ) nl s} ≤ b s)
    (hQ : ∑ s ∈ range m₀, (N : ℝ≥0∞) ^ (s + 1) * b s ≤ ENNReal.ofReal (sc (-c) N)) :
    Measure.pi (fun _ : Fin N => μ₁) {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl σ W r n Z} ≤
      ENNReal.ofReal (Real.exp (γk * logScale N + 2 * γk + n * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
  have hfc := fc_count μ₁ N m₀ W.card r n (fun z : Phase => z.2) measurable_snd
    (fun a => (W.equivFin.symm a).1) (fun s => fo2_E μ₁ φ t₀ N (K + 1) (fo2_ext σ) nl s)
    (fun s => fo2_E_meas μ₁ φ t₀ N (K + 1) (fo2_ext σ) nl s) b hb (ENNReal.ofReal (sc (-c) N)) hQ
  have hsub := measure_mono (μ := Measure.pi (fun _ : Fin N => μ₁)) (fo2_Ev_sub_fc μ₁ φ t₀ N m₀ nl K σ W r n)
  have hs0 : 0 ≤ sc (-c) N := fo2_sc_nonneg _ _
  have hfact0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hfactT : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 : (n.factorial : ℝ≥0∞) * Measure.pi (fun _ : Fin N => μ₁)
      {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl σ W r n Z} ≤
      (N : ℝ≥0∞) ^ r * ((W.card + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n * (ENNReal.ofReal (sc (-c) N)) ^ n := by
    calc (n.factorial : ℝ≥0∞) * Measure.pi (fun _ : Fin N => μ₁)
          {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl σ W r n Z}
        ≤ (n.factorial : ℝ≥0∞) * Measure.pi (fun _ : Fin N => μ₁)
          {Z : Config N | ∃ R : Finset (Fin N), R.card = r ∧ ∃ T : Fin n → Finset (Fin N),
            (∀ i, Disjoint R (T i)) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
            ∀ i, ∃ s < m₀, ∃ t : Fin (s + 1) → Fin N, Function.Injective t ∧
              Set.range t = (T i : Set (Fin N)) ∧
              ∃ v : Pos, (v, fun a => Z (t a)) ∈ fo2_E μ₁ φ t₀ N (K + 1) (fo2_ext σ) nl s ∧
                ((∃ a : Fin W.card, v = (W.equivFin.symm a).1) ∨ (∃ j ∈ R, v = (Z j).2) ∨
                  ∃ i' < i, ∃ j ∈ T i', v = (Z j).2)} := by
          gcongr
      _ ≤ _ := hfc
  have hN0' : (0 : ℝ) ≤ (N : ℝ) ^ r := by positivity
  have hx0' : (0 : ℝ) ≤ (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n := by positivity
  have hY : (N : ℝ≥0∞) ^ r * ((W.card + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n *
      (ENNReal.ofReal (sc (-c) N)) ^ n =
      ENNReal.ofReal ((N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hN0' hx0'), ENNReal.ofReal_mul hN0',
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_pow hs0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have h2 : (n.factorial : ℝ≥0∞) * Measure.pi (fun _ : Fin N => μ₁)
      {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl σ W r n Z} ≤
      ENNReal.ofReal ((N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) :=
    h1.trans hY.le
  have hF : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hYnn : (0 : ℝ) ≤ (N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n :=
    mul_nonneg (mul_nonneg hN0' hx0') (pow_nonneg hs0 _)
  have hmu : Measure.pi (fun _ : Fin N => μ₁) {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl σ W r n Z} ≤
      ENNReal.ofReal (((N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) /
        (n.factorial : ℝ)) := by
    calc Measure.pi (fun _ : Fin N => μ₁) {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl σ W r n Z}
        = (n.factorial : ℝ≥0∞)⁻¹ * ((n.factorial : ℝ≥0∞) *
            Measure.pi (fun _ : Fin N => μ₁) {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl σ W r n Z}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hfact0 hfactT, one_mul]
      _ ≤ (n.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((N : ℝ) ^ r *
            (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) := by gcongr
      _ = ENNReal.ofReal (((N : ℝ) ^ r * (((W.card + r + n * m₀ : ℕ)) : ℝ) ^ n * (sc (-c) N) ^ n) /
            (n.factorial : ℝ)) := by
          rw [show (n.factorial : ℝ≥0∞) = ENNReal.ofReal (n.factorial : ℝ) from
              (ENNReal.ofReal_natCast _).symm, ← ENNReal.ofReal_inv_of_pos hF,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hF.le), div_eq_inv_mul]
  exact hmu.trans (ENNReal.ofReal_le_ofReal (fo2_real_bound N m₀ r n W.card (-c) c γk hN hc rfl hγk hA hr))

/-- The union over all types of the bad events, with the exponent of each type bounded. -/
lemma fo2_bad_bound (μ₁ : Measure Phase) [IsProbabilityMeasure μ₁] (φ : ℝ → ℝ → Phase → Phase)
    (t₀ : ℝ) (N m nl m₀ : ℕ) (K β k Λ γ c F : ℝ) (hN : 2 ≤ N) (hk : 0 ≤ k) (hΛ : 0 ≤ Λ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4) (hc : 0 < c) (hLc : 2 * ((m₀ : ℝ) + 1) ≤ c * logScale N)
    (hF : ∀ l < nl, forestListSize β N k EStar (fo2_U N l) Λ ≤ F)
    (hFk : Real.log (fo2_c N m) * (nl * F) ≤ k)
    (hpair : ∀ σ : Fin nl → Finset VisitTest, (∀ l : Fin nl, σ l ∈ fo2_fam N m K β k Λ l.1) →
      ∃ b : ℕ → ℝ≥0∞,
        (∀ s < m₀, ∀ v : Pos, Measure.pi (fun _ : Fin (s + 1) => μ₁)
          {y | (v, y) ∈ fo2_E μ₁ φ t₀ N (K + 1) (fo2_ext σ) nl s} ≤ b s) ∧
        ∑ s ∈ range m₀, (N : ℝ≥0∞) ^ (s + 1) * b s ≤ ENNReal.ofReal (sc (-c) N)) :
    Measure.pi (fun _ : Fin N => μ₁)
        (⋃ ty ∈ fo2_Ty N m nl m₀ K β k Λ γ, {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 Z}) ≤
      ENNReal.ofReal (Real.exp k * Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k) *
        Real.exp (γ * k * logScale N + 2 * (γ * k) +
          k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
  have hM : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
  have hγk : 0 ≤ γ * k := mul_nonneg hγ0 hk
  have hLpos : 0 ≤ logScale N := by
    rw [fo_logScale]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.log_nonneg (by linarith)
  have hBnd_le : ∀ n : ℕ, (k / 4 ≤ (n : ℝ) * m₀) →
      (γ * k * logScale N + 2 * (γ * k) + n * (((m₀ : ℝ) + 1) - c * logScale N / 2)) ≤
      (γ * k * logScale N + 2 * (γ * k) +
        k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2)) := by
    intro n hn
    have hnM : k / (4 * ((m₀ : ℝ) + 1)) ≤ n := by
      rw [div_le_iff₀ (by positivity)]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (n : ℝ) * m₀ ≤ n * ((m₀ : ℝ) + 1) := by nlinarith
      nlinarith
    have hneg : ((m₀ : ℝ) + 1) - c * logScale N / 2 ≤ 0 := by linarith
    have := mul_le_mul_of_nonpos_right hnM hneg
    linarith
  have hterm : ∀ ty ∈ fo2_Ty N m nl m₀ K β k Λ γ,
      Measure.pi (fun _ : Fin N => μ₁) {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 Z} ≤
        ENNReal.ofReal (Real.exp (γ * k * logScale N + 2 * (γ * k) +
          k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
    intro ty hty
    obtain ⟨hprod, hcond⟩ := Finset.mem_filter.1 hty
    obtain ⟨hfam, hWr⟩ := Finset.mem_product.1 hprod
    obtain ⟨hW, hrn⟩ := Finset.mem_product.1 hWr
    obtain ⟨hr, -⟩ := Finset.mem_product.1 hrn
    have hWcard : ((ty.2.1).card : ℝ) ≤ γ * k := (Finset.mem_filter.1 hW).2
    have hrle : ((ty.2.2.1 : ℕ) : ℝ) ≤ γ * k := by
      have h1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have h2 : (ty.2.2.1 : ℝ) ≤ ⌊γ * k⌋₊ := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le hγk)
    have hkn : k / 4 ≤ (ty.2.2.2 : ℝ) * m₀ := by
      have : k / 4 ≤ k / 2 - γ * k := by nlinarith
      linarith [hcond]
    obtain ⟨b, hb, hQ⟩ := hpair ty.1 (Fintype.mem_piFinset.1 hfam)
    have hTy := fo2_type_meas μ₁ φ t₀ N m₀ nl K ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 hN c (γ * k) hc hγk
      hWcard hrle b hb hQ
    exact hTy.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hBnd_le _ hkn)))
  have hcard := fo2_Ty_card N m nl m₀ hN K β k Λ γ F hk hΛ hγ0 (by linarith) hF hFk
  calc Measure.pi (fun _ : Fin N => μ₁)
        (⋃ ty ∈ fo2_Ty N m nl m₀ K β k Λ γ, {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 Z})
      ≤ ∑ ty ∈ fo2_Ty N m nl m₀ K β k Λ γ, Measure.pi (fun _ : Fin N => μ₁)
          {Z | fo2_Ev μ₁ φ t₀ N m₀ K nl ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 Z} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _ty ∈ fo2_Ty N m nl m₀ K β k Λ γ, ENNReal.ofReal (Real.exp (γ * k * logScale N +
          2 * (γ * k) + k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) :=
        Finset.sum_le_sum hterm
    _ = ((fo2_Ty N m nl m₀ K β k Λ γ).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (γ * k * logScale N +
          2 * (γ * k) + k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((fo2_Ty N m nl m₀ K β k Λ γ).card : ℝ) * Real.exp (γ * k * logScale N +
          2 * (γ * k) + k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp k * Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k) *
          Real.exp (γ * k * logScale N + 2 * (γ * k) +
            k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)

end ChaosF.Proofs
