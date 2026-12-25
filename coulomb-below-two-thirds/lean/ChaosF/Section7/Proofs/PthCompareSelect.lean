module

public import ChaosF.Section7.Proofs.PthCompareTerms
public import ChaosF.Section7.Proofs.PthCompareBudget

/-! # Restricting all five displacement estimates to the same set of pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ c : ℝ} {S₀ S : Finset (Fin N)}

theorem pth_tiny_mono {a d : ℝ} (hN : 2 ≤ N) (hh : 0 ≤ L.I.h) (ha : d ≤ a) :
    tiny L a ≤ tiny L d := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg ha))
    (by unfold likelihoodScale; positivity)

def pth_restricted (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
    (κ K c' d : ℝ) (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (X : Bool → ℝ → Fin N → Fin N → ℝ) : Prop :=
  ∃ R a, (∀ i j, R i j → Q i j) ∧ d ≤ a ∧
    SmallSum F L Z U κ a S (Kept F L Z K c' S R) X

noncomputable def pth_W (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (κ : ℝ) (b : Bool) (z : ℝ) :=
  Ww F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T')

theorem pth_restrict_sum {Q : Fin N → Fin N → Prop} {d : ℝ}
    {X : Bool → ℝ → Fin N → Fin N → ℝ}
    (h : pth_restricted F L Z U κ K c' d S Q X) (hN : 2 ≤ N) (hh : 0 ≤ L.I.h)
    (b : Bool) (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (hx : ∀ i j, 0 ≤ X b z i j) :
    pth_total S (Kept F L Z K c' S Q) (fun i j => pth_W F L Z U κ b z i j * X b z i j) ≤
      tiny L d := by
  obtain ⟨R,a,hR,ha,hs⟩ := h
  refine (pth_total_restrict S _ (Kept F L Z K c' S R) _ ?_ ?_).trans
    ((hs b z hz).trans (pth_tiny_mono hN hh ha))
  · exact fun i j hk => ⟨fun hr => hk.1 (hR i j hr),hk.2⟩
  · intro i _ j _ _ _
    exact mul_nonneg (by unfold pth_W Ww charge; split <;> positivity) (hx i j)

structure pth_selection (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
    (κ K c' d M : ℝ) (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop) : Prop where
  reg : ∀ i j, ¬ Q i j → RegPair F L Z K c' S i j
  pair : ∀ b, pth_total S Q (pth_pair_cost F L Z U b) ≤ 8 * M
  mark : ∀ b, pth_total S (fun i j => ¬ Q i j) (pth_mark_cost F L Z U b) ≤ M
  mult : ∀ b, pth_total S (fun i j => ¬ Q i j) (pth_mult_cost F L Z U b) ≤ M
  suf : pth_restricted F L Z U κ K c' d S Q (pth_x_omit_suf F L Z U S)
  step : pth_restricted F L Z U κ K c' d S Q (pth_x_omit_step F L Z S)
  prop : pth_restricted F L Z U κ K c' d S Q (pth_x_prop F L Z S)
  err : pth_restricted F L Z U κ K c' d S Q (pth_x_err F L Z U S)
  dir : pth_restricted F L Z U κ K c' d S Q (fun b z => pth_direct_sup F L Z U b κ z)

theorem pth_compare_select {D B d : ℝ} (hp : F.P.Ok) (ho : L.Ok F D)
    (hN : 2 ≤ N) (hh : 0 ≤ L.I.h) (hb : 1 ≤ B) (hΛ : Λ ≤ B) (hd : d ≤ c)
    (h : pth_comparison F L Z U κ K c' Λ c S₀ S)
    (he : SmallUpTo F L Z U κ K c' B d S (pth_x_err F L Z U S)) :
    ∃ Q, pth_selection F L Z U κ K c' d (B * (L.I.P * sStar2 F.E N + tiny L d)) S Q := by
  let M := B * (L.I.P * sStar2 F.E N + tiny L d)
  have hP : 0 ≤ L.I.P := (show 0 ≤ likelihoodScale N by unfold likelihoodScale; positivity).trans ho.allow.1
  have hS : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have ht₀ : 0 ≤ tiny L d := by unfold tiny likelihoodScale; positivity
  have hcost {A a : ℝ} (hA : A ≤ B) (ha : d ≤ a) :
      A * (L.I.P * sStar2 F.E N) + tiny L a ≤ M := by
    unfold M
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hA (mul_nonneg hP hS))
      ((pth_tiny_mono hN hh ha).trans (le_mul_of_one_le_left ht₀ hb))
  obtain ⟨_,_,_,hl,dl,hlg⟩ := h.large_displacement
  obtain ⟨_,_,_,hm,dm,Qm,_,cm,sm⟩ := h.marker_excess
  obtain ⟨_,_,_,hn,dn,Qn,_,cn,sn⟩ := h.mult_excess
  obtain ⟨_,_,_,hs,ds,Qs,_,cs,ss⟩ := h.omitted_suffix
  obtain ⟨_,_,_,ht,dt,Qt,_,ct,st⟩ := h.omitted_step
  obtain ⟨_,_,_,hr,dr,Qr,_,cr,sr⟩ := h.propagation
  obtain ⟨Qe,_,ce,se⟩ := he
  obtain ⟨_,_,_,hi,di,Qi,_,ci,si⟩ := h.direct_pair
  let Q := fun i j => ¬RegPair F L Z K c' S i j ∨ Qm i j ∨ Qn i j ∨ Qs i j ∨ Qt i j ∨ Qr i j ∨ Qe i j ∨ Qi i j
  have hreg : ∀ i j, ¬ Q i j → RegPair F L Z K c' S i j :=
    fun i j hq => by_contra fun hn => hq (.inl hn)
  have subm : ∀ i j, Qm i j → Q i j := fun _ _ hx => Or.inr (Or.inl hx)
  have subn : ∀ i j, Qn i j → Q i j := fun _ _ hx => Or.inr (Or.inr (Or.inl hx))
  have subs : ∀ i j, Qs i j → Q i j := fun _ _ hx => Or.inr (Or.inr (Or.inr (Or.inl hx)))
  have subt : ∀ i j, Qt i j → Q i j := fun _ _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have subr : ∀ i j, Qr i j → Q i j := fun _ _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
  have sube : ∀ i j, Qe i j → Q i j := fun _ _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))
  have subi : ∀ i j, Qi i j → Q i j := fun _ _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hx)))))))
  refine ⟨Q,hreg,?_,?_,?_,
    ⟨Qs,_,subs,hd.trans ds,ss⟩,
    ⟨Qt,_,subt,hd.trans dt,st⟩,
    ⟨Qr,_,subr,hd.trans dr,sr⟩,
    ⟨Qe,_,sube,le_rfl,se⟩,
    ⟨Qi,_,subi,hd.trans di,si⟩⟩
  · intro b
    have join (R R' : Fin N → Fin N → Prop) {a a' : ℝ}
        (h₁ : pth_total S R (pth_pair_cost F L Z U b) ≤ a)
        (h₂ : pth_total S R' (pth_pair_cost F L Z U b) ≤ a') :
        pth_total S (fun i j => R i j ∨ R' i j) (pth_pair_cost F L Z U b) ≤ a + a' :=
      (pth_total_union S R R' _ (fun i _ j _ _ _ =>
        (pth_compare_costs F L Z U hp ho b i j).1)).trans (add_le_add h₁ h₂)
    have base {R : Fin N → Fin N → Prop} {A a : ℝ} (hc : Cheap F L Z U A a S R)
        (hA : A ≤ B) (ha : d ≤ a) : pth_total S R (pth_pair_cost F L Z U b) ≤ M :=
      (hc b).trans (hcost hA ha)
    refine (join _ _ (base hlg (hl.trans hΛ) (hd.trans dl)) <|
      join _ _ (base cm (hm.trans hΛ) (hd.trans dm)) <|
      join _ _ (base cn (hn.trans hΛ) (hd.trans dn)) <|
      join _ _ (base cs (hs.trans hΛ) (hd.trans ds)) <|
      join _ _ (base ct (ht.trans hΛ) (hd.trans dt)) <|
      join _ _ (base cr (hr.trans hΛ) (hd.trans dr)) <|
      join _ _ (base ce le_rfl le_rfl) <|
      (base ci (hi.trans hΛ) (hd.trans di))).trans ?_
    change M + (M + (M + (M + (M + (M + (M + M)))))) ≤ 8 * M
    exact le_of_eq (by ring)
  · intro b
    refine (pth_total_restrict S _ (fun i j => ¬ Qm i j ∧ RegPair F L Z K c' S i j) _
      (fun i j hq => ⟨fun hx => hq (subm i j hx),hreg i j hq⟩) ?_).trans
      (le_trans (le_of_eq ?_) ((sm b).trans (hcost (hm.trans hΛ) (hd.trans dm))))
    · exact fun i _ j _ _ _ => (pth_compare_costs F L Z U hp ho b i j).2.1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter]
  · intro b
    refine (pth_total_restrict S _ (fun i j => ¬ Qn i j ∧ RegPair F L Z K c' S i j) _
      (fun i j hq => ⟨fun hx => hq (subn i j hx),hreg i j hq⟩) ?_).trans
      (le_trans (le_of_eq ?_) ((sn b).trans (hcost (hn.trans hΛ) (hd.trans dn))))
    · exact fun i _ j _ _ _ => (pth_compare_costs F L Z U hp ho b i j).2.2
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter]

end ChaosF.Proofs
