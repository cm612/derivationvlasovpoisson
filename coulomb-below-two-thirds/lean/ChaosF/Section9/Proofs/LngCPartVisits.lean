module

public import ChaosF.Section9.Proofs.LngCPartTwice
public import ChaosF.Section9.Proofs.LngCPartMean

/-! Apply the two-visit estimate to the lists selected from the slab tests. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc live)
open S9 Classical

theorem lngC_part_visits {N : ℕ} (P : Pm) (D : Block N) (hP : 0 < P.C)
    (hv : TwoVisit P D) (I : Finset (Fin N)) (hI : I ⊆ D.Oᶜ)
    (sec : Bool) (hsec : sec = true → ∀ i ∈ I, Sec D i)
    (δ a B U : ℝ) (K k Ω m : ℕ) (X : ℕ → Finset (Fin N))
    (F : Fin N → ℕ → Finset (Fin N)) (t : Fin N → ℕ → Fin N → ℝ)
    (τ : ℕ → Fin N → VisitTest) (hδ : 0 < δ) (hδp : (N:ℝ)^(-(P.m:ℝ)) ≤ δ)
    (ha : 0 < a) (hU : 0 ≤ U)
    (hF : ∀ i ∈ I, ∀ l ∈ Finset.range K, F i l ⊆ X l)
    (hΩ : ∀ l ∈ Finset.range K, (X l).card ≤ Ω) (hpos : 0 < Ω) (hm : I.card < 2^m)
    (hh : ∀ i ∈ I, ∀ u : ℝ, Ω ≤ k * (∑ l ∈ Finset.range K,
      ((F i l).filter fun j => δ ≤ |u-t i l j|).card))
    (hτ : ∀ l ∈ Finset.range K, ∀ j ∈ X l,
      (τ l j).start = (l:ℝ)*a ∧ (τ l j).len = a ∧ (τ l j).B = B ∧ (τ l j).U = U ∧
      LOk P D (τ l j) ∧ B/U ≤ (N:ℝ)^(-P.κ)*δ)
    (hhit : ∀ i ∈ I, ∀ l ∈ Finset.range K, ∀ j ∈ F i l, Hits P D (τ l j) (t i l j) i) :
    (I.card:ℝ) ≤ cap (N:=N) P (2*((2*m*k:ℕ):ℝ)*K)
      ((if sec then sc xrho N else 1)*(N*((((2*m*k:ℕ):ℝ)^2)*(U^2*B^4)*((K:ℝ)*a)*(4/δ^2)))) := by
  obtain ⟨S, hS, ht⟩ := lngC_part_twice I (Finset.range K) X F hF k Ω m hΩ hpos hm t δ hh
  obtain ⟨L, hL, hLok, hcard, hmean⟩ := lngC_part_mean P D δ a B U K (2*m*k) S τ hδ ha hU
    (fun l hl => (hS l hl).2) (fun l hl j hj => hτ l hl j ((hS l hl).1 hj))
  let Q (i : Fin N) := ∃ x ∈ L, ∃ y ∈ L, ∃ u v, δ ≤ |u-v| ∧ Hits P D x u i ∧ Hits P D y v i
  have hQ (i : Fin N) (hi : i ∈ I) : Q i := by
    obtain ⟨l, hl, j, hj, hf, l', hl', j', hj', hf', hsep⟩ := ht i hi
    exact ⟨τ l j, hL l hl j hj, τ l' j', hL l' hl' j' hj', t i l j, t i l' j', hsep,
      hhit i hi l hl j hf, hhit i hi l' hl' j' hf'⟩
  have hout (i : Fin N) (hi : i ∈ I) : i ∉ D.O := Finset.mem_compl.mp (hI hi)
  have hcount := hv L L δ hδp (fun x hx => hLok x (by simpa only [Finset.union_self] using hx))
  let s : ℝ := if sec then sc xrho N else 1
  have hsub : (I.card : ℝ) ≤ cap (N:=N) P ((L.card : ℝ) + L.card)
      (s * ((N : ℝ) * ∑ x ∈ L, ∑ y ∈ L, VisitTest.meanSharp δ x y)) := by
    cases sec with
    | false =>
      have hle : I ⊆ live D.O Q := by
        intro i hi
        simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hout i hi, hQ i hi⟩
      have hc : (I.card : ℝ) ≤ ((live D.O Q).card : ℝ) := by exact_mod_cast Finset.card_le_card hle
      simpa only [s, Bool.false_eq_true, if_false, one_mul] using hc.trans hcount.1
    | true =>
      have hle : I ⊆ live D.O (fun i => Sec D i ∧ Q i) := by
        intro i hi
        simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hout i hi, hsec rfl i hi, hQ i hi⟩
      have hc : (I.card : ℝ) ≤ ((live D.O (fun i => Sec D i ∧ Q i)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hle
      simpa only [s, if_true] using hc.trans hcount.2
  have hs : 0 ≤ s := by
    dsimp only [s]
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · exact zero_le_one
  have hcard' : (L.card : ℝ) ≤ ((2*m*k:ℕ):ℝ)*K := by exact_mod_cast hcard
  refine hsub.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hP.le)
  · refine add_le_add ?_ le_rfl
    rw [← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcard' (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)) hs)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end ChaosF.Proofs
