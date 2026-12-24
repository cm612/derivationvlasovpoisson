module

public import ChaosF.Section2.Proofs.ImpDiff
public import ChaosF.Section2.Proofs.ImpGen
public import ChaosF.Section2.Proofs.ImpRows
public import ChaosF.Section2.Proofs.ImpDet
public import ChaosF.Section2.ExteriorDefs

/-! # Part F, Section 2: the impulse bounds of the exterior force (file ImpFinal)

`exterior_impulse_proof` is the statement of `exterior_impulse` (Section2/Exterior.lean), proved from
`iv_all` (the dyadic level bounds with the analytic shell estimate), `ro_rows`, `ro_near`, `eib_family`
and the difference bounds `rd_rows`, `rd_term`.  Helper prefix `fin_`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open scoped ENNReal

/-- A uniform threshold for the core radius `N^(-β) ≤ N^(-δd) / 16`, `β ≥ 7/10`. -/
lemma fin_core_thr (δd : ℝ) (hδ : δd < 7 / 10) :
    ∃ N₀ : ℕ, ∀ β : ℝ, 7 / 10 ≤ β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      coreRadius β N ≤ (N : ℝ) ^ (-δd) / 16 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 7 / 10 - δd := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; linarith
  refine ⟨⌈(16 : ℝ) ^ (1 / g)⌉₊ + 2, fun β hβ N hN hN2 => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNM : (16 : ℝ) ^ (1 / g) ≤ N :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈(16 : ℝ) ^ (1 / g)⌉₊ ≤ N by omega))
  have h16 : (16 : ℝ) ≤ (N : ℝ) ^ g := by
    have h1 : ((16 : ℝ) ^ (1 / g)) ^ g = 16 := by
      rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hg0.ne', Real.rpow_one]
    calc (16 : ℝ) = ((16 : ℝ) ^ (1 / g)) ^ g := h1.symm
      _ ≤ (N : ℝ) ^ g := Real.rpow_le_rpow (by positivity) hNM hg0.le
  have hcore : coreRadius β N = (N : ℝ) ^ (-δd) * (N : ℝ) ^ (-(β - δd)) := by
    unfold coreRadius
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hexp : (N : ℝ) ^ (-(β - δd)) ≤ (N : ℝ) ^ (-g) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hg]; linarith)
  have hinv : (N : ℝ) ^ (-g) ≤ 1 / 16 := by
    rw [Real.rpow_neg hN0.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h16
  rw [hcore]
  calc (N : ℝ) ^ (-δd) * (N : ℝ) ^ (-(β - δd)) ≤ (N : ℝ) ^ (-δd) * (1 / 16) :=
        mul_le_mul_of_nonneg_left (le_trans hexp hinv) (Real.rpow_nonneg hN0.le _)
    _ = (N : ℝ) ^ (-δd) / 16 := by ring

/-- The degenerate step `a = b`: all impulses vanish. -/
lemma fin_degen {N : ℕ} (Λ' h d : ℝ) (Y : ℝ → Fin N → Pos) (a : ℝ) (hΛ : 0 ≤ Λ')
    (hp : 0 ≤ likelihoodScale N) (hq : 0 ≤ charge N) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hr : 0 ≤ scD N * likelihoodScale N ^ (1 / 3 : ℝ)) :
    ExteriorImpulseBounds (N := N) Λ' h d a a Y := by
  refine ⟨fun _ => 0, ?_, ?_, ?_, ∅, ?_, ?_⟩
  · intro i t ht
    rw [Set.uIcc_self, Set.mem_singleton_iff] at ht
    subst ht
    simp [impulseVec]
  · intro i
    exact mul_nonneg hΛ (div_nonneg (mul_nonneg (mul_nonneg hp hq) hh) (sq_nonneg _))
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact mul_nonneg hΛ hh
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hΛ hp
  · intro i _
    exact mul_nonneg hΛ (mul_nonneg hh (add_nonneg hr (div_nonneg hq (sq_nonneg _))))

/-- The numerical side conditions of `eib_family` at the exterior exponents. -/
lemma fin_facts {N : ℕ} (hN2 : 2 ≤ N) {δd δh : ℝ} (hd_lo : 1 / 3 ≤ δd) (hd_hi : δd < 7 / 10)
    (hh_pos : 0 < δh) :
    1 ≤ likelihoodScale N ∧ (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-δd) ∧ (N : ℝ) ^ (-δd) ≤ iv_r N ∧
      (N : ℝ)⁻¹ ≤ iv_r N ∧ ((N : ℝ) ^ 15)⁻¹ ≤ iv_r N ∧
      ((N : ℝ) ^ 15)⁻¹ ≤ likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2 ∧
      2 * (N : ℝ) * (((N : ℝ) ^ 15)⁻¹) ^ 2 * (N : ℝ) ^ (-δh) ≤ 1 ∧
      (N : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (iu_n N) ≤ ((N : ℝ) ^ 15)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNne : (N : ℝ) ≠ 0 := hN0.ne'
  have p1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hN1 (by norm_num [eta])
  have hscD : (N : ℝ)⁻¹ ≤ scD N := by
    unfold scD
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hscD_d : (N : ℝ) ^ (-δd) ≤ scD N := by
    unfold scD
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hscD_nonneg : 0 ≤ scD N := by unfold scD; positivity
  have hr_scD : scD N ≤ iv_r N := by
    unfold iv_r
    exact le_mul_of_one_le_right hscD_nonneg (Real.one_le_rpow p1 (by norm_num))
  have hinv_d : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-δd) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hinv_r : (N : ℝ)⁻¹ ≤ iv_r N := hscD.trans hr_scD
  have hd_le_one : (N : ℝ) ^ (-δd) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hd_nonneg : 0 ≤ (N : ℝ) ^ (-δd) := Real.rpow_nonneg hN0.le _
  have h15 : (N : ℝ) ≤ (N : ℝ) ^ 15 := le_self_pow₀ hN1 (by norm_num)
  have hw_inv : ((N : ℝ) ^ 15)⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN0 h15
  have hw0 : 0 ≤ ((N : ℝ) ^ 15)⁻¹ := by positivity
  have hq : charge N = (N : ℝ)⁻¹ := iv_charge N
  have hF6 : ((N : ℝ) ^ 15)⁻¹ ≤ likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2 := by
    rw [hq, le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hN0 _) 2)]
    have hd2 : ((N : ℝ) ^ (-δd)) ^ 2 ≤ 1 := pow_le_one₀ hd_nonneg hd_le_one
    calc ((N : ℝ) ^ 15)⁻¹ * ((N : ℝ) ^ (-δd)) ^ 2 ≤ ((N : ℝ) ^ 15)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hd2 hw0
      _ = ((N : ℝ) ^ 15)⁻¹ := mul_one _
      _ ≤ (N : ℝ)⁻¹ := hw_inv
      _ = 1 * (N : ℝ)⁻¹ := (one_mul _).symm
      _ ≤ likelihoodScale N * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right p1 (by positivity)
  have hh_le_one : (N : ℝ) ^ (-δh) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hhalf : (N : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN2'
  have hF8 : 2 * (N : ℝ) * (((N : ℝ) ^ 15)⁻¹) ^ 2 * (N : ℝ) ^ (-δh) ≤ 1 := by
    calc 2 * (N : ℝ) * (((N : ℝ) ^ 15)⁻¹) ^ 2 * (N : ℝ) ^ (-δh)
        ≤ 2 * (N : ℝ) * (((N : ℝ) ^ 15)⁻¹) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hh_le_one (by positivity)
      _ = 2 * (N : ℝ) * (((N : ℝ) ^ 15)⁻¹) ^ 2 := mul_one _
      _ ≤ 2 * (N : ℝ) * ((N : ℝ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw_inv 2) (by positivity)
      _ = 2 * (N : ℝ)⁻¹ := by field_simp
      _ ≤ 1 := by linarith
  have hF9 : (N : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (iu_n N) ≤ ((N : ℝ) ^ 15)⁻¹ := by
    have hp20 := (iu_pow_bounds (show 1 ≤ N by omega)).1
    have h1 : (1 / 2 : ℝ) ^ (iu_n N) ≤ 1 / (N : ℝ) ^ 20 := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hp20
    calc (N : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (iu_n N) ≤ (N : ℝ) ^ 5 * (1 / (N : ℝ) ^ 20) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((N : ℝ) ^ 15)⁻¹ := by field_simp
  exact ⟨p1, hinv_d, hscD_d.trans hr_scD, hinv_r, hw_inv.trans hinv_r, hF6, hF8, hF9⟩

/-- `(N^(-1/3)) · (likelihoodScale N)^(1/3) ≤ 1`. -/
lemma fin_iv_le_one {N : ℕ} (hN2 : 2 ≤ N) : iv_r N ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold iv_r ChaosF.scD likelihoodScale
  rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])

/-- Clamped row field of the kernel `Kd` at fixed `Z`, `S`. -/
noncomputable def fin_rowY {N : ℕ} (Kd : Pos → Pos) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (Z : Fin N → Phase) (S : Finset (Fin N)) :
    ℝ → Fin N → Pos :=
  fun u i => outRow Kd f (ro_cl a b u) (fun j => φ (ro_cl a b u) a (Z j)) S i

/-- Clamped terminal field of the kernel `Kd` at threshold `ℓ`. -/
noncomputable def fin_termY {N : ℕ} (Kd : Pos → Pos) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b ℓ : ℝ) (Z : Fin N → Phase) (S : Finset (Fin N)) :
    ℝ → Fin N → Pos :=
  fun u i => outRowTerminal Kd f φ a b ℓ (ro_cl a b u) Z S i

lemma fin_rowY_eq {N : ℕ} {Kd : Pos → Pos} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {a b : ℝ} {Z : Fin N → Phase} {S : Finset (Fin N)} {u : ℝ} (hu : u ∈ uIcc a b) (i : Fin N) :
    fin_rowY Kd f φ a b Z S u i = outRow Kd f u (fun j => φ u a (Z j)) S i := by
  simp only [fin_rowY, ro_id hu]

lemma fin_termY_eq {N : ℕ} {Kd : Pos → Pos} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {a b ℓ : ℝ} {Z : Fin N → Phase} {S : Finset (Fin N)} {u : ℝ} (hu : u ∈ uIcc a b) (i : Fin N) :
    fin_termY Kd f φ a b ℓ Z S u i = outRowTerminal Kd f φ a b ℓ u Z S i := by
  simp only [fin_termY, ro_id hu]

/-- The impulse bounds for one `N` and one pair `a ≠ b`, from the level bounds of `iu_Good`,
the clamped row bounds and the difference bounds. -/
theorem fin_N {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf δd δh β : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {N : ℕ} {a b Λ C : ℝ} {K : ℕ} {S : Finset (Fin N)}
    {Z : Fin N → Phase} (hexp : ExteriorExponents (100315 * eta) δd δh) (hΛ : 1 ≤ Λ) (hC : 0 < C)
    (hN2 : 2 ≤ N) (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T)
    (hab : |b - a| ≤ (N : ℝ) ^ (-δh))
    (hG : ∀ m, 1 ≤ m → m ≤ iu_n N → ∀ k < 2 ^ m, iu_Good χ ζ β δd δh f φ a b S Λ m k Z)
    (R : Finset (Fin N)) (hcard : (R.card : ℝ) ≤ Λ * logScale N ^ K * likelihoodScale N)
    (hsum : ∀ i ∉ R, ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), ∫ u in uIoc a b,
        charge N * ‖outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) ((φ u a (Z i)).1 - (φ u a (Z k)).1) -
          outForce χ ζ (coreRadius β N) (iv_r N) ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖ ≤
        Λ * logScale N ^ K * ((N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2)))
    (hε : 0 < coreRadius β N)
    (hNear : ∀ u, ∀ x : Pos, ∫ z', ‖outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (x - (φ (ro_cl a b u) a z').1) -
        outForce χ ζ (coreRadius β N) (iv_r N) (x - (φ (ro_cl a b u) a z').1)‖ ∂(RepulsiveChaos.markLaw f a) ≤ C * iv_r N)
    (hDm : ∀ i, Measurable (fun u => fin_rowY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b Z S u i))
    (hDb : ∀ u i, ‖fin_rowY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b Z S u i‖ ≤ (N : ℝ) ^ 5)
    (hDtm : ∀ i, Measurable (fun u => fin_termY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) Z S u i))
    (hDtb : ∀ u i, ‖fin_termY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) Z S u i‖ ≤ (N : ℝ) ^ 5)
    (hRm : ∀ i, Measurable (fun u => fin_rowY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b Z S u i))
    (hRb : ∀ u i, ‖fin_rowY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b Z S u i‖ ≤ (N : ℝ) ^ 5)
    (hRtm : ∀ i, Measurable (fun u => fin_termY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b (iv_ell N δh) Z S u i))
    (hRtb : ∀ u i, ‖fin_termY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b (iv_ell N δh) Z S u i‖ ≤ (N : ℝ) ^ 5) :
    ExteriorImpulseBounds (eib_const Λ C (logScale N) K) ((N : ℝ) ^ (-δh)) ((N : ℝ) ^ (-δd)) a b
        (fun u i => outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f u (fun j => φ u a (Z j)) S i) ∧
      ExteriorImpulseBounds (eib_const Λ C (logScale N) K) ((N : ℝ) ^ (-δh)) ((N : ℝ) ^ (-δd)) a b
        (fun u i => outRowTerminal (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) u Z S i) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hp, hinv_d, hdr, hinv_r, hwr, hwd, hw3, hwM⟩ := fin_facts hN2 hexp.d_le hexp.core hexp.h_pos
  have hd0 : (0 : ℝ) < (N : ℝ) ^ (-δd) := Real.rpow_pos_of_pos hN0 _
  have hh0 : (0 : ℝ) < (N : ℝ) ^ (-δh) := Real.rpow_pos_of_pos hN0 _
  have hr0 : (0 : ℝ) < iv_r N := lt_of_lt_of_le (inv_pos.2 hN0) hinv_r
  have hq0 : 0 ≤ charge N := rd_charge_nonneg N
  have hL := eib_L_ge_one hN2
  have hn := eib_iu_n_le hN2
  have hΛ0 : 0 ≤ Λ := by linarith
  have hLK : 0 ≤ logScale N ^ K := pow_nonneg (by linarith) _
  have hX : 0 ≤ (N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2) :=
    mul_nonneg hh0.le (add_nonneg hr0.le (div_nonneg hq0 (sq_nonneg _)))
  have hQ0 : 0 ≤ (Λ * logScale N ^ K + C) * ((N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2)) :=
    mul_nonneg (add_nonneg (mul_nonneg hΛ0 hLK) hC.le) hX
  have hw0 : (0 : ℝ) ≤ ((N : ℝ) ^ 15)⁻¹ := by positivity
  -- level bounds of the clamped fields (unclamped levels from `iu_Good`)
  have hdlR : ∀ m, 1 ≤ m → m ≤ iu_n N → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => fin_rowY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b Z S u i) a b m k‖ ≤
        Λ * (likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2) * ((1 / 2 : ℝ) ^ m * |b - a|) := by
    intro m hm1 hmn k hk i
    have c := hG m hm1 hmn k hk
    unfold iu_Good at c
    obtain ⟨c1, -, -, -, -, -⟩ := c
    have e := eib_id_congr (g := fun u => fin_rowY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b Z S u i)
      (g' := fun u => outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f u (fun j => φ u a (Z j)) S i)
      hk (fun u hu => fin_rowY_eq hu i)
    rw [e]; exact c1 i
  have hdsqR : ∀ m, 1 ≤ m → m ≤ iu_n N → ∀ k < 2 ^ m,
      ∑ i, ‖id_int (fun u => fin_rowY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b Z S u i) a b m k‖ ^ 2 ≤
        Λ * logScale N ^ 3 * ((1 / 2 : ℝ) ^ m * |b - a|) := by
    intro m hm1 hmn k hk
    have c := hG m hm1 hmn k hk
    unfold iu_Good at c
    obtain ⟨-, c2, -, -, -, -⟩ := c
    have e : ∀ i, id_int (fun u => fin_rowY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b Z S u i) a b m k =
        id_int (fun u => outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f u (fun j => φ u a (Z j)) S i) a b m k :=
      fun i => eib_id_congr hk (fun u hu => fin_rowY_eq hu i)
    simp only [e]; exact c2
  have hrlR : ∀ m, 1 ≤ m → m ≤ iu_n N → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => fin_rowY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b Z S u i) a b m k‖ ≤
        Λ * iv_r N * ((1 / 2 : ℝ) ^ m * |b - a|) := by
    intro m hm1 hmn k hk i
    have c := hG m hm1 hmn k hk
    unfold iu_Good at c
    obtain ⟨-, -, c3, -, -, -⟩ := c
    have e := eib_id_congr (g := fun u => fin_rowY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b Z S u i)
      (g' := fun u => outRow (outForce χ ζ (coreRadius β N) (iv_r N)) f u (fun j => φ u a (Z j)) S i)
      hk (fun u hu => fin_rowY_eq hu i)
    rw [e]; exact c3 i
  have hdlT : ∀ m, 1 ≤ m → m ≤ iu_n N → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => fin_termY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) Z S u i) a b m k‖ ≤
        Λ * (likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2) * ((1 / 2 : ℝ) ^ m * |b - a|) := by
    intro m hm1 hmn k hk i
    have c := hG m hm1 hmn k hk
    unfold iu_Good at c
    obtain ⟨-, -, -, c4, -, -⟩ := c
    have e := eib_id_congr (g := fun u => fin_termY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) Z S u i)
      (g' := fun u => outRowTerminal (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) u Z S i)
      hk (fun u hu => fin_termY_eq hu i)
    rw [e]; exact c4 i
  have hdsqT : ∀ m, 1 ≤ m → m ≤ iu_n N → ∀ k < 2 ^ m,
      ∑ i, ‖id_int (fun u => fin_termY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) Z S u i) a b m k‖ ^ 2 ≤
        Λ * logScale N ^ 3 * ((1 / 2 : ℝ) ^ m * |b - a|) := by
    intro m hm1 hmn k hk
    have c := hG m hm1 hmn k hk
    unfold iu_Good at c
    obtain ⟨-, -, -, -, c5, -⟩ := c
    have e : ∀ i, id_int (fun u => fin_termY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) Z S u i) a b m k =
        id_int (fun u => outRowTerminal (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) u Z S i) a b m k :=
      fun i => eib_id_congr hk (fun u hu => fin_termY_eq hu i)
    simp only [e]; exact c5
  have hrlT : ∀ m, 1 ≤ m → m ≤ iu_n N → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => fin_termY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b (iv_ell N δh) Z S u i) a b m k‖ ≤
        Λ * iv_r N * ((1 / 2 : ℝ) ^ m * |b - a|) := by
    intro m hm1 hmn k hk i
    have c := hG m hm1 hmn k hk
    unfold iu_Good at c
    obtain ⟨-, -, -, -, -, c6⟩ := c
    have e := eib_id_congr (g := fun u => fin_termY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b (iv_ell N δh) Z S u i)
      (g' := fun u => outRowTerminal (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b (iv_ell N δh) u Z S i)
      hk (fun u hu => fin_termY_eq hu i)
    rw [e]; exact c6 i
  -- difference bound for the rows
  have hRowR : ∀ i ∉ R, ∫ u in uIoc a b,
      ‖fin_rowY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b Z S u i -
        fin_rowY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b Z S u i‖ ≤
      (Λ * logScale N ^ K + C) * ((N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2)) := fun i hi =>
    (rd_rows hχ hζ hf hφ ha hb hε hd0 hr0 Z S i).trans
      ((hsum i hi).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) hX))
  -- difference bound for the terminal
  have hRtermR : ∀ i ∉ R, ∫ u in uIoc a b,
      ‖fin_termY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) Z S u i -
        fin_termY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b (iv_ell N δh) Z S u i‖ ≤
      (Λ * logScale N ^ K + C) * ((N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2)) := by
    intro i hi
    have hT := rd_term (ℓ := iv_ell N δh) hχ hζ hf hφ ha hb hε hd0 hr0 (show 0 < N by omega) Z S i hC.le hNear
    have k1 : iv_r N * |b - a| ≤ iv_r N * (N : ℝ) ^ (-δh) := mul_le_mul_of_nonneg_left hab hr0.le
    have k2 : iv_r N * (N : ℝ) ^ (-δh) ≤ (N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2) := by
      nlinarith [mul_nonneg hh0.le (div_nonneg hq0 (sq_nonneg ((N : ℝ) ^ (-δd))))]
    have k3 : C * iv_r N * |b - a| ≤ C * ((N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2)) := by
      calc C * iv_r N * |b - a| = C * (iv_r N * |b - a|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (k1.trans k2) hC.le
    exact hT.trans ((add_le_add (hsum i hi) k3).trans_eq (by ring))
  have hRowE := eib_family (a := a) (b := b) (h := (N : ℝ) ^ (-δh)) (d := (N : ℝ) ^ (-δd)) (Λ := Λ)
    (Cn := C) (M := (N : ℝ) ^ 5) (w := ((N : ℝ) ^ 15)⁻¹)
    (Q := (Λ * logScale N ^ K + C) * ((N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2)))
    (n := iu_n N) (K := K) (fin_rowY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b Z S)
    (fin_rowY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b Z S) hDm hRm hDb hRb (by positivity)
    hh0 hab hd0 hΛ0 hC.le hL hn hp hq0 hdlR hdsqR hrlR hw0 hwM hwr hwd hw3 R hcard hQ0 le_rfl hRowR
  have hTermE := eib_family (a := a) (b := b) (h := (N : ℝ) ^ (-δh)) (d := (N : ℝ) ^ (-δd)) (Λ := Λ)
    (Cn := C) (M := (N : ℝ) ^ 5) (w := ((N : ℝ) ^ 15)⁻¹)
    (Q := (Λ * logScale N ^ K + C) * ((N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2)))
    (n := iu_n N) (K := K) (fin_termY (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) Z S)
    (fin_termY (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b (iv_ell N δh) Z S) hDtm hRtm hDtb hRtb
    (by positivity) hh0 hab hd0 hΛ0 hC.le hL hn hp hq0 hdlT hdsqT hrlT hw0 hwM hwr hwd hw3 R hcard hQ0 le_rfl
    hRtermR
  exact ⟨eib_transfer (Y := fun u i => outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f u (fun j => φ u a (Z j)) S i)
      (fun u hu i => (fin_rowY_eq hu i).symm) hRowE,
    eib_transfer (Y := fun u i => outRowTerminal (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b (iv_ell N δh) u Z S i)
      (fun u hu i => (fin_termY_eq hu i).symm) hTermE⟩

/-- The impulse bounds of the exterior force: the statement of `exterior_impulse`. -/
theorem exterior_impulse_proof (χ ζ : ℝ → ℝ) (hχ : RadialCutoff χ) (hζ : Cutoff ζ) (δd δh : ℝ)
    (hexp : ExteriorExponents (100315 * eta) δd δh) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, |b - a| ≤ (N : ℝ) ^ (-δh) → ∀ S : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw f a N) G ∧ ∀ Z ∈ G,
        let d := (N : ℝ) ^ (-δd)
        let h := (N : ℝ) ^ (-δh)
        let Kout := outForce χ ζ (coreRadius β N) d
        ExteriorImpulseBounds (C * logScale N ^ m) h d a b (fun u i => outRow Kout f u (fun j => φ u a (Z j)) S i) ∧
        ExteriorImpulseBounds (C * logScale N ^ m) h d a b (outRowTerminal Kout f φ a b (logScale N ^ 2 * h) · Z S) := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, 0, fun β _ f hf => absurd hf.C_pos hCf⟩
  obtain ⟨Λ, hΛ1, K, N₁, hall⟩ := iv_all hχ hζ hCf hexp ha₀
  obtain ⟨N₂, hrows⟩ := ro_rows (T := T) (pad := pad) (Cf := Cf) (cf := cf) hχ hζ
  obtain ⟨C, hC, hnear⟩ := ro_near (T := T) (pad := pad) (Cf := Cf) (cf := cf) hCf hχ hζ
  obtain ⟨N₃, hcoreN⟩ := fin_core_thr δd hexp.core
  refine ⟨1802 * (Λ + 1) + C, by linarith, K + 5, N₁ + N₂ + N₃, ?_⟩
  intro β hβ f hf φ hφ N hN hN2 a ha b hb hdist S
  have hβ1 : (7 : ℝ) / 10 ≤ β := by unfold BetaRange at hβ; exact hβ.1
  have hN1 : N₁ ≤ N := by omega
  have hN2' : N₂ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpad := hf.pad_pos
  obtain ⟨hp1, hinv_d, hdr, hinv_r, -, -, -, -⟩ := fin_facts hN2 hexp.d_le hexp.core hexp.h_pos
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hq0 : 0 ≤ charge N := rd_charge_nonneg N
  have hd0 : (0 : ℝ) < (N : ℝ) ^ (-δd) := Real.rpow_pos_of_pos hN0 _
  have hεd := hcoreN β hβ1 N hN3 hN2
  have hd1 : (N : ℝ) ^ (-δd) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith [hexp.d_le])
  have hr1 : iv_r N ≤ 1 := fin_iv_le_one hN2
  have hr0 : (0 : ℝ) < iv_r N := lt_of_lt_of_le (inv_pos.2 hN0) hinv_r
  have hεr : coreRadius β N ≤ iv_r N / 16 := by linarith
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hN0 _
  by_cases hab : a = b
  · subst hab
    refine ⟨Set.univ, ⟨MeasurableSet.univ, ?_⟩, fun Z _ => ?_⟩
    · rw [Set.compl_univ, measure_empty]; exact zero_le
    · dsimp only
      have hLm : 0 ≤ logScale N ^ (K + 5) := pow_nonneg (by linarith [eib_L_ge_one hN2]) _
      have hΛ' : 0 ≤ (1802 * (Λ + 1) + C) * logScale N ^ (K + 5) := mul_nonneg (by linarith) hLm
      have hr' : 0 ≤ scD N * likelihoodScale N ^ (1 / 3 : ℝ) :=
        mul_nonneg (by unfold scD; positivity) (Real.rpow_nonneg (by linarith) _)
      have hd' : 0 ≤ (N : ℝ) ^ (-δd) := Real.rpow_nonneg hN0.le _
      have hh' : 0 ≤ (N : ℝ) ^ (-δh) := Real.rpow_nonneg hN0.le _
      exact ⟨fin_degen _ _ _ _ _ hΛ' hp0 hq0 hh' hd' hr', fin_degen _ _ _ _ _ hΛ' hp0 hq0 hh' hd' hr'⟩
  · obtain ⟨G, hGm, hGμ, hGood⟩ := hall f hf φ hφ β hβ N hN1 hN2 a ha b hb hab hdist S
    refine ⟨G, ⟨hGm, by rw [one_mul, neg_mul]; exact hGμ⟩, fun Z hZ => ?_⟩
    obtain ⟨hlev, R, hcard, hsum⟩ := hGood Z hZ
    dsimp only
    have hDd := fun (ℓ : ℝ) (i : Fin N) => hrows hf hφ hβ hN2' hN2 ha hb hinv_d hd1 hεd ℓ Z S i
    have hDr := fun (ℓ : ℝ) (i : Fin N) => hrows hf hφ hβ hN2' hN2 ha hb hinv_r hr1 hεr ℓ Z S i
    have hNear : ∀ u, ∀ x : Pos, ∫ z', ‖outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (x - (φ (ro_cl a b u) a z').1) -
        outForce χ ζ (coreRadius β N) (iv_r N) (x - (φ (ro_cl a b u) a z').1)‖ ∂(RepulsiveChaos.markLaw f a) ≤ C * iv_r N :=
      fun u x => hnear hf hφ (iv_mem hpad ha) (iv_mem hpad (ro_mem_Icc ha hb u)) hε hd0 hdr hεd hεr x
    exact fin_N hχ hζ hf hφ hexp hΛ1 hC hN2 ha hb hdist hlev R hcard hsum hε hNear
      (fun i => (hDd (iv_ell N δh) i).1.1) (fun u i => (hDd (iv_ell N δh) i).1.2 u)
      (fun i => (hDd (iv_ell N δh) i).2.1) (fun u i => (hDd (iv_ell N δh) i).2.2 u)
      (fun i => (hDr (iv_r N) i).1.1) (fun u i => (hDr (iv_r N) i).1.2 u)
      (fun i => (hDr (iv_ell N δh) i).2.1) (fun u i => (hDr (iv_ell N δh) i).2.2 u)

end ChaosF.Proofs
