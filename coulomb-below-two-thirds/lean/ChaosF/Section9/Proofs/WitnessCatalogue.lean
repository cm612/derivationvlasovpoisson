module
public import ChaosF.Section9.Proofs.WitnessArithmetic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem witness_catalogue_union {Ω 𝒞 : Type*} [MeasurableSpace Ω] [Fintype 𝒞]
    (P : Measure Ω) (N m : ℕ) (C₀ a K p : ℝ) (A : 𝒞 → ℝ) (B : 𝒞 → Set Ω)
    (hN : 2 ≤ N) (hC : 0 < C₀) (ha : 0 < a)
    (hp : Real.log (2*(N:ℝ)) ≤ p) (hK : 2*C₀+a+m+3 ≤ K)
    (hA : ∀ c, 0 ≤ A c ∧ A c ≤ (N:ℝ)^m)
    (hcat : ∀ s : ℝ, 0 ≤ s → ((Finset.univ.filter fun c => A c ≤ s).card:ℝ)
      ≤ Real.exp (C₀*(s+1)*Real.log (2*(N:ℝ))))
    (hB : ∀ c, P (B c) ≤ ENNReal.ofReal (Real.exp (-K*(A c*Real.log (2*(N:ℝ))+p)))) :
    P (⋃ c, B c) ≤ ENNReal.ofReal (Real.exp (-a*p)) := by
  classical
  let L := Real.log (2*(N:ℝ))
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < L := Real.log_pos (by linarith)
  change L ≤ p at hp
  have hKpos : 0 < K := by linarith
  let bins := Finset.range (N^m+1)
  let cats := fun s : ℕ => Finset.univ.filter fun c => ⌊A c⌋₊ = s
  let U := fun s => ⋃ c ∈ cats s, B c
  have hcover : (⋃ c, B c) ⊆ ⋃ s ∈ bins, U s := by
    intro z hz
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hz
    apply Set.mem_iUnion.mpr
    refine ⟨⌊A c⌋₊, Set.mem_iUnion.mpr ⟨?_, Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨?_,hc⟩⟩⟩⟩
    · apply Finset.mem_range.mpr
      have hh : (⌊A c⌋₊:ℝ) ≤ ((N^m:ℕ):ℝ) := (Nat.floor_le (hA c).1).trans (by exact_mod_cast (hA c).2)
      exact Nat.lt_succ_of_le (by exact_mod_cast hh)
    · simp [cats]
  have hbin (s : ℕ) : P (U s) ≤ ENNReal.ofReal (Real.exp (-(a+m+2)*p)) := by
    have hcard : ((cats s).card:ℝ) ≤ Real.exp (C₀*((s:ℝ)+2)*L) := by
      have hh : cats s ⊆ Finset.univ.filter fun c => A c ≤ (s:ℝ)+1 := by
        intro c hc
        have he : ⌊A c⌋₊ = s := (Finset.mem_filter.mp hc).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa only [he] using (Nat.lt_floor_add_one (A c)).le
      have hhcard : ((cats s).card:ℝ) ≤ ((Finset.univ.filter fun c => A c ≤ (s:ℝ)+1).card:ℝ) := by exact_mod_cast Finset.card_le_card hh
      exact hhcard.trans
        (by simpa only [add_assoc, one_add_one_eq_two] using hcat ((s:ℝ)+1) (by positivity))
    have ht (c : 𝒞) (hc : c ∈ cats s) :
        P (B c) ≤ ENNReal.ofReal (Real.exp (-K*((s:ℝ)*L+p))) := by
      apply (hB c).trans
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have he : ⌊A c⌋₊ = s := (Finset.mem_filter.mp hc).2
      have hs : (s:ℝ) ≤ A c := by rw [← he]; exact Nat.floor_le (hA c).1
      change -K*(A c*L+p) ≤ -K*((s:ℝ)*L+p)
      nlinarith [mul_le_mul_of_nonneg_right hs hL.le,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hL.le) hKpos.le]
    calc
      _ ≤ ∑ c ∈ cats s, P (B c) := measure_biUnion_finset_le _ _
      _ ≤ ∑ c ∈ cats s, ENNReal.ofReal (Real.exp (-K*((s:ℝ)*L+p))) :=
        Finset.sum_le_sum ht
      _ = ENNReal.ofReal (∑ _c ∈ cats s, Real.exp (-K*((s:ℝ)*L+p))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_const, nsmul_eq_mul]
        calc
          _ ≤ Real.exp (C₀*((s:ℝ)+2)*L)*Real.exp (-K*((s:ℝ)*L+p)) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
          _ = Real.exp (C₀*((s:ℝ)+2)*L-K*((s:ℝ)*L+p)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            have h1 : 0 ≤ (K-C₀)*(s:ℝ)*L := mul_nonneg (mul_nonneg (by linarith) (by positivity)) hL.le
            have h2 : 0 ≤ (K-(2*C₀+a+m+2))*p := mul_nonneg (by linarith) (hL.le.trans hp)
            have h3 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*C₀ by positivity)
            nlinarith
  have hbins : ((bins.card:ℕ):ℝ) ≤ Real.exp ((m+1)*L) := by
    dsimp [bins]
    rw [Finset.card_range, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rw [show ((m:ℝ)+1)*L=((m+1:ℕ):ℝ)*L by push_cast; ring, Real.exp_natCast_mul, show Real.exp L=2*(N:ℝ) by exact Real.exp_log (by positivity)]
    rw [pow_succ]
    have hpow : (N:ℝ)^m ≤ (2*(N:ℝ))^m := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hpow1 : 1 ≤ (N:ℝ)^m := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ 2*(N:ℝ) by positivity)]
  calc
    _ ≤ P (⋃ s ∈ bins, U s) := measure_mono hcover
    _ ≤ ∑ s ∈ bins, P (U s) := measure_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ bins, ENNReal.ofReal (Real.exp (-(a+m+2)*p)) :=
      Finset.sum_le_sum fun s _ => hbin s
    _ = ENNReal.ofReal (∑ _s ∈ bins, Real.exp (-(a+m+2)*p)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ Real.exp ((m+1)*L) * Real.exp (-(a+m+2)*p) :=
          mul_le_mul_of_nonneg_right hbins (Real.exp_pos _).le
        _ = Real.exp ((m+1)*L-(a+m+2)*p) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (m:ℝ)+1 by positivity)])

end ChaosF.Proofs
