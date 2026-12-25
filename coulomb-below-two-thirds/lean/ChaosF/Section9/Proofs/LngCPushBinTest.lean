module

public import ChaosF.Section9.LongDefs

/-! # Partner visit counts in a velocity bin -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

theorem lngC_push_apart_mono {N : ℕ} {D : Block N} {M A : Finset (Fin N × Fin N)}
    (h : Apart D M) (hs : A ⊆ M) : Apart D A :=
  ⟨fun e he => h.1 e (hs he), fun e he e' he' hne => h.2 e (hs he) e' (hs he') hne⟩

theorem lngC_push_bin_test {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hm : 2 ≤ P.m) (hp : PartnerVisit P D) (b : ℝ)
    (hb : -(73 / 1000 : ℝ) ≤ b ∧ b ≤ 0)
    (A : Finset VisitTest) (hA : ∀ τ ∈ A, LOk P D τ)
    (hmean : ∀ d w : ℝ, (d = xD ∧ w = 0) ∨ (d = xf ∧ w = xrho) →
      sc w N * ((N * ∑ τ ∈ A, τ.mean) * (N * sc xT N * sc (xT + d) N ^ 2 * sc b N ^ 4)) ≤
        (N : ℝ) ^ (-(2 * P.κ)) * D.k)
    (θ : ℝ) (hcap : ∀ M : ℝ, M ≤ (N : ℝ) ^ (-(2 * P.κ)) * D.k →
      cap (N := N) P A.card M ≤ θ * D.k)
    (M : Finset (Fin N × Fin N)) (hM : Apart D M)
    (he : ∀ e ∈ M, ¬ Sec D e.1 ∧ (∃ τ ∈ A, ∃ u, Hits P D τ u e.1) ∧
      Meets D (P.Lv N * sc (xT + (if Sec D e.2 then xf else xD)) N) (P.Lv N * sc b N) e.1 e.2) :
    (M.card : ℝ) ≤ 2 * (θ * D.k) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnp := zero_lt_one.trans_le hn
  have hmr : (2 : ℝ) ≤ P.m := by exact_mod_cast hm
  have hv : sc b N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn hb.2
  let S := M.filter (fun e => Sec D e.2)
  let U := M.filter (fun e => ¬ Sec D e.2)
  let F := fun d => (N * ∑ τ ∈ A, τ.mean) * (N * sc xT N * sc (xT + d) N ^ 2 * sc b N ^ 4)
  have hregular (d : ℝ) (hd : d = xD ∨ d = xf) (B : Finset (Fin N × Fin N)) (hB : B ⊆ M)
      (hBd : ∀ e ∈ B, (if Sec D e.2 then xf else xD) = d) :
      (B.card : ℝ) ≤ cap (N := N) P A.card (F d) ∧
        ((∀ e ∈ B, Sec D e.2) → (B.card : ℝ) ≤ cap (N := N) P A.card (sc xrho N * F d)) := by
    have hd₁ : -1 ≤ xT + d := by
      rcases hd with rfl | rfl <;> norm_num [xT, xD, xf, eta]
    have hd₂ : d ≤ b := by
      rcases hd with rfl | rfl <;> norm_num [xD, xf, eta] <;> linarith [hb.1]
    refine hp A (sc (xT + d) N) (sc b N) hA ?_ hv ?_ B (lngC_push_apart_mono hM hB) ?_
    · intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      · exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hb.1])
    · unfold sc
      rw [← Real.rpow_add hnp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    · intro e h
      simpa only [hBd e h] using he e (hB h)
  have hS := (hregular xf (Or.inr rfl) S (Finset.filter_subset _ _)
    (fun e h => if_pos (Finset.mem_filter.mp h).2)).2 (fun e h => (Finset.mem_filter.mp h).2)
  have hU := (hregular xD (Or.inl rfl) U (Finset.filter_subset _ _)
    (fun e h => if_neg (Finset.mem_filter.mp h).2)).1
  have hSm := hmean xf xrho (Or.inr ⟨rfl, rfl⟩)
  have hUm : F xD ≤ (N : ℝ) ^ (-(2 * P.κ)) * D.k := by
    simpa only [F, sc, Real.rpow_zero, one_mul] using hmean xD 0 (Or.inl ⟨rfl, rfl⟩)
  have hcard : (S.card : ℝ) + U.card = M.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := M) (fun e => Sec D e.2)
  linarith only [hcard, hS.trans (hcap _ hSm), hU.trans (hcap _ hUm)]

end ChaosF.Proofs
