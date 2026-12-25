module

public import ChaosF.Section7.Proofs.ArrBatchScale
public import ChaosF.Section7.Proofs.ArrBatchDet
public import Mathlib.Data.Finset.Option

/-! Simultaneous batch tests and their deterministic deletion sets. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset
open scoped ENNReal

private noncomputable def hat_tests_batch_decode {α : Type} {m : ℕ} (G : Finset α)
    (c : Fin m → Option ↥G) : Finset α := by
  classical
  exact univ.biUnion fun i => (c i).toFinset.image Subtype.val

private lemma hat_tests_batch_decode_ok {α : Type} {m : ℕ} (G : Finset α) (c : Fin m → Option ↥G) :
    hat_tests_batch_decode G c ⊆ G ∧ (hat_tests_batch_decode G c).card ≤ m := by
  classical
  constructor
  · intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hi
    exact y.property
  · unfold hat_tests_batch_decode
    calc
      _ ≤ ∑ i : Fin m, ((c i).toFinset.image Subtype.val).card := card_biUnion_le
      _ ≤ ∑ _i : Fin m, 1 := sum_le_sum fun i _ =>
        card_image_le.trans (by cases c i <;> simp)
      _ = _ := by simp

private lemma hat_tests_batch_encode {α : Type} {m : ℕ} (G A : Finset α) (hA : A ⊆ G)
    (hm : A.card ≤ m) : ∃ c : Fin m → Option ↥G, hat_tests_batch_decode G c = A := by
  classical
  let e := A.equivFin.symm
  let c (i : Fin m) : Option ↥G := if hi : (i : ℕ) < A.card then
    some ⟨(e ⟨i, hi⟩).val, hA (e ⟨i, hi⟩).property⟩ else none
  refine ⟨c, ?_⟩
  ext x
  unfold hat_tests_batch_decode
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
    by_cases hi' : (i : ℕ) < A.card
    · have he : y = ⟨(e ⟨i, hi'⟩).val, hA (e ⟨i, hi'⟩).property⟩ := by
        simpa only [c, dite_eq_left hi', Option.toFinset_some, Finset.mem_singleton] using hy
      rw [he]
      exact (e ⟨i, hi'⟩).property
    · simp [c, hi'] at hy
  · intro hx
    let j := e.symm ⟨x, hx⟩
    let i : Fin m := Fin.castLE hm j
    have hi : (i : ℕ) < A.card := j.isLt
    refine mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨(⟨x, hA hx⟩ : ↥G), ?_, rfl⟩⟩
    have hij : (⟨i, hi⟩ : Fin A.card) = j := Fin.ext rfl
    simp only [c, dite_eq_left hi, hij, j, Equiv.apply_symm_apply, Option.toFinset_some, Finset.mem_singleton]

theorem hat_tests_batch_test (a C : ℝ) (ha : 0 < a) (hC : 0 < C) (n g d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ F : ℝ, 1 ≤ F →
      ∀ (α : Type) (G : Finset α), G.card ≤ N ^ g →
      ∀ (Ω : Type) [MeasurableSpace Ω], ∀ (μ : Measure Ω) (Q : Ω → α → (Fin d → Fin N) → Prop),
      (∀ A ⊆ G, ∀ t : ℕ, μ {Z | ∃ M : Fin t → Fin d → Fin N,
        Function.Injective (Function.uncurry M) ∧ ∀ e, ∃ x ∈ A, Q Z x (M e)} ≤
          ENNReal.ofReal ((C * logScale N ^ n * (A.card : ℝ) * F) ^ t / t.factorial)) →
      ∃ H : Set (Ω), (MeasurableSet H ∧ μ Hᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N))) ∧ ∀ Z ∈ H, ∃ D : Finset (Fin N),
        (D.card : ℝ) ≤ B * logScale N ^ (n + 1) * likelihoodScale N ∧
          ∀ x ∈ G, ∀ k : ℕ, ∀ M : Fin k → Fin d → Fin N, Function.Injective (Function.uncurry M) →
            (∀ e, Q Z x (M e) ∧ ∀ i, M e i ∉ D) → (k : ℝ) ≤ B * logScale N ^ (n + 1) * F := by
  classical
  obtain ⟨B, hB, N₀, hscale⟩ := arr_batch_scale a C ha hC n g
  refine ⟨((d : ℝ) + 1) * B, by positivity, N₀, ?_⟩
  intro N hN₀ hN F hF α G hG Ω _ μ Q htest
  obtain ⟨m, k, hm, _, hk, hbudget, hscale⟩ := hscale N hN₀ hN F hF
  let b := (C * logScale N ^ n * (m : ℝ) * F) ^ (m * k) / ((m * k).factorial : ℝ)
  let Bad (A : Finset α) : Set (Ω) := {Z | ∃ M : Fin (m * k) → Fin d → Fin N,
    Function.Injective (Function.uncurry M) ∧ ∀ e, ∃ x ∈ A, Q Z x (M e)}
  let J := Fin m → Option ↥G
  let E := ⋃ c : J, Bad (hat_tests_batch_decode G c)
  have hL : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hprob (c : J) : μ (Bad (hat_tests_batch_decode G c)) ≤ ENNReal.ofReal b := by
    have hA := hat_tests_batch_decode_ok G c
    refine (htest _ hA.1 (m*k)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((hat_tests_batch_decode G c).card : ℝ) ≤ m := by exact_mod_cast hA.2
    dsimp [b]
    gcongr
  have hj : (Fintype.card J : ℝ) ≤ ((N : ℝ)^g + 1)^m := by
    have hG' : (G.card : ℝ) ≤ (N : ℝ)^g := by exact_mod_cast hG
    simp only [J, Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Fintype.card_coe,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    gcongr
  have hE : μ E ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) := by
    calc
      _ ≤ ∑' _c : J, ENNReal.ofReal b :=
        (measure_iUnion_le _).trans (tsum_le_tsum hprob)
      _ = ENNReal.ofReal ((Fintype.card J : ℝ) * b) := by
        rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hj hb).trans hscale)
  let H := (toMeasurable μ E)ᶜ
  refine ⟨H, ⟨(measurableSet_toMeasurable μ E).compl, ?_⟩, ?_⟩
  · simpa only [H, compl_compl, measure_toMeasurable, one_mul] using hE
  intro Z hZ
  have hnone : ¬ ∃ A : Finset α, A ⊆ G ∧ A.card ≤ m ∧
      ∃ M : Fin (m*k) → Fin d → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, ∃ x ∈ A, Q Z x (M e) := by
    rintro ⟨A, hA, hAm, hbad⟩
    obtain ⟨c, hc⟩ := hat_tests_batch_encode G A hA hAm
    apply hZ
    apply subset_toMeasurable μ E
    exact mem_iUnion.mpr ⟨c, hc.symm ▸ hbad⟩
  obtain ⟨D, hD, havoid⟩ := arr_batch_det G (Q Z) k m hm hnone
  refine ⟨D, ?_, ?_⟩
  · have hD' : (D.card : ℝ) ≤ (d : ℝ) * (((m-1)*k : ℕ) : ℝ) := by exact_mod_cast hD
    have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
    calc
      _ ≤ (d : ℝ) * (B * logScale N ^ (n + 1) * likelihoodScale N) :=
        hD'.trans (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _))
      _ ≤ ((d : ℝ) + 1) * (B * logScale N ^ (n + 1) * likelihoodScale N) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (mul_nonneg hB.le (pow_nonneg hL _)) hp)
      _ = _ := by ring
  · intro x hx l M hM hMQ
    have hl : l < k := by
      by_contra! hkl
      let e := Fin.castLE hkl
      refine havoid x hx ⟨M ∘ e, ?_, fun i => hMQ (e i)⟩
      intro u v huv
      have heq : (e u.1, u.2) = (e v.1, v.2) := hM huv
      have hfst : e u.1 = e v.1 := congrArg Prod.fst heq
      have hsnd : u.2 = v.2 := Prod.mk.inj heq |>.2
      exact Prod.ext (Fin.castLE_injective hkl hfst) hsnd
    have hl' : (l : ℝ) ≤ k := by exact_mod_cast hl.le
    exact hl'.trans (hk.trans (by
      have h₀ : 0 ≤ B * logScale N ^ (n + 1) * F := by positivity
      calc
        _ ≤ ((d : ℝ) + 1) * (B * logScale N ^ (n + 1) * F) :=
          le_mul_of_one_le_left h₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
        _ = _ := by ring))

end ChaosF.Proofs
