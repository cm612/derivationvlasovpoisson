module

public import ChaosF.Section9.Proofs.LngCLateMatch
public import ChaosF.Section9.Proofs.LngCLatePrior

/-! # Slow neighbours of exceptional and fast predecessors (L10720–10797) -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries VisitTest sc)
open S9 Set Classical

variable {N : ℕ} {P : Pm} {D : Block N}

def lngC_LateHit (P : Pm) (D : Block N) (J : Finset VisitTest) (i : Fin N) : Prop :=
  ∃ τ ∈ J, ∃ u, Hits P D τ u i

theorem lngC_late_mass (hN : 2 ≤ N) (J : Finset VisitTest)
    (hκ : 0 < P.κ) (hk : 0 ≤ D.k)
    (hJ : (J.card : ℝ) ≤ sc (-(3 * P.κ)) N * D.k)
    (hj : ∀ τ ∈ J, LOk P D τ ∧ τ.mean ≤ sc (75/1000 - 1) N) :
    (N : ℝ) * (∑ τ ∈ J, τ.mean) ≤ D.k * sc (75/1000) N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hle : (J.card : ℝ) ≤ D.k := hJ.trans (mul_le_of_le_one_left hk
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)))
  calc
    _ ≤ (N:ℝ) * (∑ _τ ∈ J, sc (75/1000 - 1) N) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ h => (hj τ h).2) (by positivity)
    _ ≤ (N:ℝ) * (D.k * sc (75/1000 - 1) N) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (dps_sc_pos hN _).le)
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [mul_left_comm, show (N:ℝ) * sc (75/1000 - 1) N = sc (75/1000) N by
        unfold sc
        rw [Real.rpow_sub (zero_lt_one.trans_le hn),Real.rpow_one]
        field_simp]

theorem lngC_late_except (P : Pm) (hκ : 0<P.κ ∧ P.κ≤1/1000000000)
    (hPm : 2≤P.m) (hc : 0<P.C) (θ : ℝ) (hθ : 0<θ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N →
      ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N), Ready P D T pad Cf cf f →
      ∀ (E : Finset (Fin N)), Disjoint E D.O → (E.card : ℝ) ≤ ξ * D.k →
      ∀ J : Finset VisitTest, (J.card : ℝ) ≤ sc (-(3 * P.κ)) N * D.k →
      (∀ τ ∈ J, LOk P D τ ∧ τ.mean ≤ sc (75/1000 - 1) N) →
      ∃ W : Finset (Fin N), (W.card : ℝ) ≤ θ * D.k ∧
        ∀ (H : Entries N) (l j : Fin N), l ∉ D.O → j ∉ D.O → ¬Sec D j →
        (j = l ∨ lngC_LateEdge P D H l j) →
        (j ∈ E ∨ (j ≠ l ∧ lngC_LateHit P D J j)) → l ∈ W := by
  let m := (P.m₀:ℝ)
  let ξ := θ / (1 + m*(1 + 2*m))
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hξ : 0 < ξ := by unfold ξ; positivity
  obtain ⟨Nc,hcap⟩ := lngC_push_cap P hκ.1 hc ξ hξ
  obtain ⟨Na,habs⟩ := lp_absorb 16 (1/1000) (by norm_num)
  refine ⟨ξ,hξ,Nc+Na,?_⟩
  intro N hn hN T pad Cf cf f D hr E he hE J hJ hj
  let y := sc (xT+xD) N
  let V := sc xVd N
  let F := Finset.univ.filter fun e : Fin N × Fin N =>
    e.1 ∉ D.O ∧ e.2 ∉ D.O ∧ e.1 ≠ e.2 ∧ ¬Sec D e.1 ∧ lngC_LateHit P D J e.1 ∧
      Meets D (P.Lv N * y) (P.Lv N * V) e.1 e.2
  obtain ⟨M,hMF,ha,B,_,hb,hB,hcover⟩ := lngC_push_match P D hr.physical.omitted hr.launch.size F
    (by
      intro e he'
      obtain ⟨_,h₁,h₂,h₃,_⟩ := Finset.mem_filter.mp he'
      exact ⟨h₁,h₂,h₃⟩)
  have hk := (show 0≤likelihoodScale N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hr.k_low
  have hN₁ : 1≤N := by omega
  have hnr : (1:ℝ) ≤ N := by exact_mod_cast hN₁
  have hlow : ∀ x ∈ ({y,V} : Set ℝ), (N:ℝ)^(-(P.m:ℝ)) ≤ x := by
    have hpm : (2:ℝ) ≤ P.m := by exact_mod_cast hPm
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> apply Real.rpow_le_rpow_of_exponent_le hnr <;>
      norm_num [xT,xD,xVd,eta] <;> linarith
  have hV : V ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnr (by norm_num [xVd,eta])
  have hy : y ≤ sc xT N * V := by
    rw [show sc xT N * V = sc (xT+xVd) N by exact (Real.rpow_add (zero_lt_one.trans_le hnr) _ _).symm]
    exact dps_sc_mono hN₁ (by norm_num [xT,xD,xVd,eta])
  have hp := (hr.lists.partner J y V (fun τ h => (hj τ h).1) hlow hV hy M ha
    (fun e h => (Finset.mem_filter.mp (hMF h)).2.2.2.2)).1
  have hM : (M.card:ℝ) ≤ ξ*D.k := by
    apply hp.trans
    apply hcap N (by omega) hN _ _ _ hr.k_low
    · exact hJ.trans (mul_le_mul_of_nonneg_right
        (dps_sc_mono hN₁ (by linarith only [hκ.1])) hk)
    · have hmass := lngC_late_mass hN J hκ.1 hk hJ hj
      have hf := (lngC_late_products hN P hκ (habs N (by omega))).1
      have hpos := dps_sc_pos hN xT
      apply (mul_le_mul_of_nonneg_right hmass (by positivity :
        0 ≤ (N:ℝ) * sc xT N * y^2 * V^4)).trans
      rw [mul_assoc, mul_comm _ D.k]
      exact mul_le_mul_of_nonneg_left hf hk
  let G := SimpleGraph.fromRel fun l j => l ∉ D.O ∧ j ∉ D.O ∧
    Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l j
  let C := fun j => Finset.univ.filter (fun l => G.Reachable j l)
  let W := (E ∪ B).biUnion C
  refine ⟨W,?_,?_⟩
  · have hb' : (B.card:ℝ) ≤ 2*m*(M.card:ℝ) := by unfold m; exact_mod_cast hB
    have hcount : ((E ∪ B).card:ℝ) ≤ (E.card:ℝ) + B.card := by
      exact_mod_cast Finset.card_union_le _ _
    have htot : ((E ∪ B).card:ℝ) ≤ (1 + 2*m)*(ξ*D.k) := by
      linarith only [hcount,hE,hb',mul_le_mul_of_nonneg_left hM (show 0≤2*m by positivity)]
    calc
      _ ≤ ∑ j ∈ E ∪ B, ((C j).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s:=E ∪ B) (t:=C))
      _ ≤ ∑ _ ∈ E ∪ B, m := by
        refine Finset.sum_le_sum fun j hj' => hr.sources.slow j ?_
        intro ho
        rcases Finset.mem_union.mp hj' with h | h
        · exact Finset.disjoint_left.mp he h ho
        · exact Finset.disjoint_left.mp hb h ho
      _ = ((E ∪ B).card:ℝ)*m := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (1+2*m)*(ξ*D.k)*m := mul_le_mul_of_nonneg_right htot hm
      _ ≤ (1 + m*(1+2*m))*ξ*D.k := by linarith only [mul_nonneg hξ.le hk]
      _ = θ*D.k := by unfold ξ; rw [mul_div_cancel₀ _ (by positivity)]
  intro H l j hlo hjo hsec hrel hex
  have mem {i : Fin N} (hi : i ∈ E ∪ B) (h : G.Reachable i l) : l ∈ W :=
    Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rcases hrel with rfl | hrel
  · exact mem (Finset.mem_union_left _ (hex.resolve_right fun h => h.1 rfl)) (.refl _)
  have hreach : G.Reachable j l := by
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hrel.1.1,Or.inr ⟨hlo,hjo,hrel.2.2⟩⟩
  rcases hex with h | ⟨hne,hh⟩
  · exact mem (Finset.mem_union_left _ h) hreach
  have hmeet : Meets D (P.Lv N * y) (P.Lv N * V) j l := by
    obtain ⟨u,hu,hd,hw⟩ := hrel.2.1
    exact ⟨u,hu,(norm_sub_rev _ _).trans_le hd,(norm_sub_rev _ _).trans_le hw⟩
  rcases hcover (j,l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjo,hlo,hne,hsec,hh,hmeet⟩) with h | h
  · exact mem (Finset.mem_union_right _ h) hreach
  · exact mem (Finset.mem_union_right _ h) (.refl _)

end ChaosF.Proofs
