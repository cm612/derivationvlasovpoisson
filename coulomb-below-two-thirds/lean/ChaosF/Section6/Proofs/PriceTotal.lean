module

public import ChaosF.Section6.Proofs.PriceSelected
public import ChaosF.Section6.Proofs.Matching

@[expose] public section

namespace ChaosF.S6

open MeasureTheory Set

private def edgeEnd {N n : ℕ} (M : Fin n → Fin N × Fin N) (e : Fin n) (b : Bool) : Fin N :=
  if b then (M e).2 else (M e).1

private theorem edgeEnd_eq {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    {e d : Fin n} {b c : Bool} (h : edgeEnd M e b = edgeEnd M d c) : e = d ∧ b = c := by
  have f {a a' : Fin n ⊕ Fin n}
      (hh : Sum.elim (fun x => (M x).1) (fun x => (M x).2) a =
        Sum.elim (fun x => (M x).1) (fun x => (M x).2) a') : a = a' := hM hh
  cases b <;> cases c
  · exact ⟨Sum.inl.inj (f h),rfl⟩
  · have h' : (Sum.inl e : Fin n ⊕ Fin n) = Sum.inr d := f h
    cases h'
  · have h' : (Sum.inr e : Fin n ⊕ Fin n) = Sum.inl d := f h
    cases h'
  · exact ⟨Sum.inr.inj (f h),rfl⟩

/-- Every directed pair of matching edges contributes one of the ordered
four-label terms in the coarse price test. The selected condition means
the cap on the coarse weight does not alter these terms. -/
theorem price_total_bound {N n : ℕ} (F : Pred) (s A Λ : ℝ) (Z : Config N)
    (S : Finset (Fin N)) (M : Fin n → Fin N × Fin N) (hN : 1 ≤ N)
    (hC : F.Coarse s Z A Λ S) (hM : F.MatchOk s A Z S M) :
    (∑ e, ∑ d ∈ Finset.univ.erase e, F.price s A Z M e d) ≤
      (scRf N/scRho N) * (Λ*(N*scTau N*scRho N*(scTau N^2*ff N)+likelihoodScale N*jStar N)) := by
  classical
  let J := Icc F.α F.θ
  let R := scRf N/scRho N
  have hR : 0 ≤ R := by simp only [R,scRf,scRho,powScale]; positivity
  let BW (i k : Fin N) := F.Bw s Z J i k
  let JW (i j : Fin N) := F.Jw s Z (A+1) (F.hor N) i j
  let v := edgeEnd M
  let Dm := Finset.univ.sigma (fun e : Fin n =>
    (Finset.univ.erase e).sigma fun _ : Fin n => (Finset.univ : Finset (Bool × Bool)))
  let Tm := S.sigma (fun i => (S.erase i).sigma fun j =>
    ((S.erase i).erase j).sigma fun k => ((S.erase i).erase j).erase k)
  let Emb : (Σ _ : Fin n, Σ _ : Fin n, Bool × Bool) ↪ (Σ _ : Fin N, Σ _ : Fin N, Σ _ : Fin N, Fin N) :=
    ⟨fun ⟨e,d,b,c⟩ => ⟨v e b,v e (!b),v d c,v d (!c)⟩,by
      rintro ⟨e,d,b,c⟩ ⟨e',d',b',c'⟩ h
      have h₁ : v e b = v e' b' := congrArg Sigma.fst h
      have h₂ : v d c = v d' c' := congrArg (fun x => x.2.2.1) h
      obtain ⟨rfl,rfl⟩ := edgeEnd_eq M hM.matching h₁
      obtain ⟨rfl,rfl⟩ := edgeEnd_eq M hM.matching h₂
      rfl⟩
  let W (p : Σ _ : Fin N, Σ _ : Fin N, Σ _ : Fin N, Fin N) :=
    JW p.1 p.2.1 * (if (F.cgraph s Z A).Adj p.2.2.1 p.2.2.2 then min 1 (BW p.1 p.2.2.1) else 0)
  have hmem (e : Fin n) (b : Bool) : v e b ∈ S := by
    cases b
    · exact (hM.mem e).1
    · exact (hM.mem e).2
  have hne (e : Fin n) (b : Bool) : v e (!b) ≠ v e b := by
    cases b
    · exact (hM.cand e).1.symm
    · exact (hM.cand e).1
  have hnd {e d : Fin n} (h : d ≠ e) (b c : Bool) : v d c ≠ v e b :=
    fun hh => h (edgeEnd_eq M hM.matching hh).1
  have hAdj (d : Fin n) (c : Bool) : (F.cgraph s Z A).Adj (v d c) (v d (!c)) := by
    have h := hM.cand d
    unfold Pred.cgraph
    rw [SimpleGraph.fromRel_adj]
    cases c
    · exact ⟨h.1,Or.inl h.2.2⟩
    · exact ⟨h.1.symm,Or.inr h.2.2⟩
  have hcap {e d : Fin n} (hd : d ≠ e) (b c : Bool) : BW (v e b) (v d c) ≤ 1 := by
    have hh := price_selected_cap F s Z (M e).1 (M e).2 (v d c) hN (hM.selected e)
      (hnd hd false c) (hnd hd true c)
    cases b
    · exact hh.1
    · exact hh.2
  have hJcomm (e : Fin n) (b : Bool) : JW (v e b) (v e (!b)) = JW (M e).1 (M e).2 := by
    cases b
    · rfl
    · exact price_Jw_comm F s (A+1) Z (F.hor N) (M e).2 (M e).1
  have hsub : Dm.map Emb ⊆ Tm := by
    intro p hp
    obtain ⟨⟨e,d,b,c⟩,h,rfl⟩ := Finset.mem_map.mp hp
    have hd : d ≠ e := (Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h).2).1).1
    refine Finset.mem_sigma.mpr ⟨hmem _ _,Finset.mem_sigma.mpr
      ⟨Finset.mem_erase.mpr ⟨hne _ _,hmem _ _⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩⟩⟩
    · exact Finset.mem_erase.mpr ⟨hnd hd (!b) c,Finset.mem_erase.mpr ⟨hnd hd b c,hmem _ _⟩⟩
    · exact Finset.mem_erase.mpr ⟨hne _ _,Finset.mem_erase.mpr
        ⟨hnd hd (!b) (!c),Finset.mem_erase.mpr ⟨hnd hd b (!c),hmem _ _⟩⟩⟩
  have hw0 (p) : 0 ≤ W p := by
    unfold W
    exact mul_nonneg (matching_Jw_nonneg _ _ _ _ _ _ _)
      (by split_ifs; exact le_min zero_le_one (matching_Bw_nonneg _ _ _ _ _ _); exact le_rfl)
  have hterm (e d : Fin n) (hd : d ≠ e) (b c : Bool) :
      W (Emb ⟨e,d,b,c⟩) = JW (M e).1 (M e).2 * BW (v e b) (v d c) := by
    change JW (v e b) (v e (!b)) *
        (if (F.cgraph s Z A).Adj (v d c) (v d (!c)) then min 1 (BW (v e b) (v d c)) else 0) = _
    rw [if_pos (hAdj d c), min_eq_right (hcap hd b c),hJcomm]
  have hprice (e d : Fin n) (hd : d ≠ e) :
      F.price s A Z M e d = R * ∑ p : Bool × Bool, W (Emb ⟨e,d,p⟩) := by
    simp_rw [hterm e d hd]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,edgeEnd,v,Bool.false_eq_true,ite_false,ite_true]
    change JW (M e).1 (M e).2 * R * (BW (M e).1 (M d).1 + BW (M e).1 (M d).2 +
      BW (M e).2 (M d).1 + BW (M e).2 (M d).2) = _
    ring
  have hEq : (∑ e, ∑ d ∈ Finset.univ.erase e, F.price s A Z M e d) =
      R * ∑ p ∈ Dm.map Emb, W p := by
    simp only [Finset.sum_map,Dm,Finset.sum_sigma,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun d hd => (hprice e d (Finset.mem_erase.mp hd).1).trans (Finset.mul_sum _ _ _)
  rw [hEq]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw0 p)).trans ?_) hR
  simpa only [Tm,W,JW,BW,J,Finset.sum_sigma,←Finset.mul_sum] using hC.sumC

theorem price_total_proof (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ)
    (_hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)),
      F.Coarse s Zh A (C*logScale N^m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M →
        (∑ e, ∑ d ∈ Finset.univ.erase e, F.price s A Zh M e d) ≤
          C' * logScale N^m * (scRf N/scRho N) *
            (N*scTau N*scRho N*(scTau N^2*ff N)+likelihoodScale N*jStar N) := by
  refine ⟨max C 1,by have := le_max_right C 1; linarith,2,?_⟩
  intro F N s hN hF Z S hC n M hM
  have hL : 0 ≤ logScale N := by
    have h : (2:ℝ) ≤ N := by exact_mod_cast hN
    exact Real.log_nonneg (by linarith)
  have hR : 0 ≤ scRf N/scRho N := by simp only [scRf,scRho,powScale]; positivity
  have hB : 0 ≤ N*scTau N*scRho N*(scTau N^2*ff N)+likelihoodScale N*jStar N := by
    simp only [ff,jStar,scTau,scRho,scRf,powScale,likelihoodScale,charge]
    positivity
  refine (price_total_bound F s A (C*logScale N^m) Z S M (by omega) hC hM).trans ?_
  calc
    _ = C*logScale N^m*(scRf N/scRho N)*
      (N*scTau N*scRho N*(scTau N^2*ff N)+likelihoodScale N*jStar N) := by ring
    _ ≤ _ := by gcongr; exact le_max_left _ _

end ChaosF.S6
