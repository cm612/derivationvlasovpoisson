module

public import ChaosF.Section9.Proofs.LngCTargetEarlier
public import ChaosF.Section9.Proofs.LngCTargetHeavy
public import ChaosF.Section9.Proofs.LngCTargetParent
public import ChaosF.Section9.Proofs.LngCTargetSlow

/-! # The two possible earlier contacts of an ordinary target -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc)
open S9 Set Classical

def lngC_Witness {N : ℕ} (P : Pm) (D : Block N) (H : Entries N) (D' : ℝ)
    (Aux : Finset Pos) (Lst : ℝ → Finset VisitTest) (i : Fin N) : Prop :=
  ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ ∃ τ ∈ Lst x, ∃ u₂, Hits P D τ u₂ i ∧
    ∃ u₁ ∈ Icc 0 D.tf, u₁ < trg D H D' i ∧ u₁ + sc (xT + x - xD) N ≤ u₂ ∧
      (((∃ v ∈ Aux, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∨
          ∃ l, l ∈ cur D H u₁ ∧ ‖(D.γ 0 i).2 - (D.γ 0 l).2‖ ≤ P.Lv N * sc (xVs x) N) ∨
        ∃ l, l ∉ cur D H u₁ ∧ l ≠ i ∧
          ‖(D.bar u₁ i).2 - (D.bar u₁ l).2‖ ≤ P.Lv N * sc (xVp x) N ∧
          ‖(D.bar u₁ i).1 - (D.bar u₁ l).1‖ ≤ P.Lv N *
            (if Sec D l then sc (xT + xf) N else sc (xT + xD) N))

def lngC_Centres {N : ℕ} (D : Block N) (H : Entries N) (t : ℝ) (Q : Finset Pos) : Prop :=
  ∀ u ∈ Ico 0 t, ∀ i ∈ cur D H u,
    (∃ q ∈ Q, ‖(D.γ u i).2 - q‖ ≤ 100 * sc (-(7 / 100)) N) ∨
    ∃ l ∈ cur D H u, ‖(D.γ u i).2 - (D.γ 0 l).2‖ ≤ 100 * sc (-(7 / 100)) N

def lngC_PriorOk {N : ℕ} (P : Pm) (D : Block N) (H : Entries N) (t : ℝ)
    (L : ℝ → Finset VisitTest) (i : Fin N) : Prop :=
  ¬ Sec D i → ∀ x, IsLvl N x → x < xD → att D H (sc x N) i ≤ min t (entry D H i) →
    lngC_FinalHit P D H L i x → lngC_NoFast D H i x

theorem lngC_target_witness {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} {D : Block N} {P : Pm} (hr : Ready P D T pad Cf cf f)
    (hP : 102 ≤ P.Lv N) (hpad : D.tf < pad) {H : Entries N} (hh : IsHistory D H)
    {i : Fin N} (hi : i ∉ D.O) {C : ℝ} (hC : 0 < C) {t D' : ℝ}
    (ht : t ∈ Icc 0 D.tf) (hd : 0 < D') {L : Finset ℝ} (hl : ∀ x, x ∈ L ↔ IsLvl N x)
    (hreg : lngC_Regular D H C) (S : Finset ℝ)
    (hs : ∀ v ∈ Icc (sc xr N / 4) ((N : ℝ) ^ (5 : ℝ)), ∃ U ∈ S, U / 2 ≤ v ∧ v ≤ 2 * U)
    (hbox : ∀ i, ∀ u ∈ Icc 0 D.tf, ‖D.γ u i‖ ≤ (N : ℝ) ^ (3 : ℝ))
    (hg : S9.guard D i ≤ sc xr N / 4)
    (hsize : 4 * (S.card : ℝ) * ((L.card : ℝ) + 1) ≤ sc (P.κ/1000) N)
    (hc : crossP D H D.tf i ≤ D' / 4) (h : D' ≤ imp D H t i)
    (A F : ℝ → Finset VisitTest) (hfirst : lngC_FirstPick D H P t (2*C+12) S A)
    (hlast : ∀ U ∈ S,
      let R := fun x s => lngC_Portion D H t (2*C+12) (D' / sc (P.κ/1000) N) U x s i
      (Sec D i → ¬ R xf 0) ∧ ¬ R xe 0 ∧
      ∀ x, IsLvl N x → R x (att D H (sc x N) i + sc (xT+x-xD) N) → lngC_FinalHit P D H F i x)
    (hp : ∀ x, IsLvl N x → ¬ lngC_PairHit P D H A F i x)
    (hprior : lngC_PriorOk P D H t F i)
    {Q : Finset Pos} (hcent : lngC_Centres D H t Q)
    (hfree : ∀ u ∈ Icc 0 D.tf, u ≤ entry D H i →
      ‖Sparse.mark (sc xT N) 0 u (D.γ u i) - Sparse.mark (sc xT N) 0 0 (D.γ 0 i)‖ ≤ sc xr N / 100) :
    lngC_Witness P D H D' Q F i := by
  have hG : 0 < sc (P.κ/1000) N :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  obtain ⟨U,hU,hheavy⟩ := lngC_target_heavy hN hr hpad H hi hC ht hd hG hl
    (fun u hu => hreg u hu i) hh S hs hbox hg hsize hc h
  obtain ⟨h₁,h₂,h₃⟩ := hlast U hU
  rcases hheavy with ⟨hsec,hf⟩ | ⟨ho,he | ⟨x,hx,hxd,ha,hf⟩⟩
  · exact (h₁ hsec hf).elim
  · exact (h₂ he).elim
  have hhit := h₃ x hx hf
  have hv := (lngC_target_trg hN hr.physical hh ht hd i h).1
  have htime := ha.le.trans hv.2
  have hprior' := hprior ho x hx hxd htime hhit
  have hs' : 4 * (S.card : ℝ) ≤ sc (P.κ/1000) N :=
    (le_mul_of_one_le_right (by positivity) (by simp : (1 : ℝ) ≤ (L.card : ℝ) + 1)).trans hsize
  have hend : D.t₀ + D.tf < T + pad := by linarith [hr.physical.start.2]
  obtain ⟨u,hu,hslow⟩ := lngC_target_earlier hN hr.physical hr.data.pad_pos hend hh hi ho hx
    ht hv ha hprior' S hs hbox hg (lngC_target_vs hN hx.1) hs' hC hreg hfirst hhit (hp x hx)
  obtain ⟨τ,hτ,v,hv',hhit'⟩ := hhit
  have hu' : u ∈ Ico 0 t := ⟨hu.1,hu.2.trans_le (htime.trans (min_le_left _ _))⟩
  have huD : u ∈ Icc 0 D.tf := ⟨hu.1,hu'.2.le.trans ht.2⟩
  have he : u ≤ entry D H i := hu.2.le.trans (htime.trans (min_le_right _ _))
  refine ⟨ho,x,hx,hxd,τ,hτ,v,hhit',u,huD,hu.2.trans ha,
    (add_le_add_left hu.2.le _).trans hv',?_⟩
  rcases hslow with ⟨l,hl,hw⟩ | ⟨l,hli,hl,hr',hw⟩
  · exact Or.inl (lngC_target_parent hN hP hx.1 (hfree u huD he) (hcent u hu' l hl) hw.le)
  exact Or.inr ⟨l,hl,hli,lngC_target_slow hN (by linarith) (st_logScale_one hN) hx.1 huD
    ho hl he (fun j hj => ⟨(hreg u huD j hj).1,(hreg u huD j hj).2.1⟩) hr' hw.le⟩

end ChaosF.Proofs
