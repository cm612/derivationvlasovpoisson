module

public import ChaosF.Section9.Proofs.LngCTargetPairs
public import ChaosF.Section9.Proofs.LngCTargetPrior
public import ChaosF.Section9.Proofs.LngCTargetFirstShell

/-! # Excluding a purely fast contribution up to first attainment -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc)
open S9 Set Classical

def lngC_FirstPick {N : ℕ} (D : Block N) (H : Entries N) (P : Pm)
    (t R : ℝ) (S : Finset ℝ) (A : ℝ → Finset VisitTest) : Prop :=
  ∀ x, IsLvl N x → ∀ U ∈ S, sc (xVs x) N / 4 ≤ U → ∀ i,
    lngC_Portion D H (min t (att D H (sc x N) i)) R
      (sc x N / sc (P.κ / 1000) N) U x 0 i →
    ∃ τ ∈ A x, ∃ u ∈ Icc 0 (min t (att D H (sc x N) i)), Hits P D τ u i

def lngC_Regular {N : ℕ} (D : Block N) (H : Entries N) (C : ℝ) : Prop :=
  ∀ u ∈ Icc 0 D.tf, ∀ i, u ≤ entry D H i →
    ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ S9.guard D i ∧
    ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ 3 * sc xT N * S9.guard D i ∧
    (¬ Sec D i → ∀ x ∈ Icc xe xD, u ≤ att D H (sc x N) i →
      ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ C * sc (xT+x) N)

def lngC_NoFast {N : ℕ} (D : Block N) (H : Entries N) (i : Fin N) (x : ℝ) : Prop :=
  partI D H (fun _ => D.tf + 1) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i ≤ sc x N / 4

theorem lngC_target_earlier {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {D : Block N} (hD : Physical D T pad f) (hpad : 0 < pad)
    (hend : D.t₀ + D.tf < T + pad) {H : Entries N} (hh : IsHistory D H)
    {P : Pm} {i : Fin N} (hi : i ∉ D.O) (ho : ¬ Sec D i) {x : ℝ} (hx : IsLvl N x)
    {t v : ℝ} (ht : t ∈ Icc 0 D.tf) (hv : v ∈ Icc 0 (min t (entry D H i)))
    (ha : att D H (sc x N) i < v) (hr : lngC_NoFast D H i x)
    (S : Finset ℝ)
    (hs : ∀ v ∈ Icc (sc xr N / 4) ((N : ℝ) ^ (5 : ℝ)), ∃ U ∈ S, U / 2 ≤ v ∧ v ≤ 2 * U)
    (hbox : ∀ i, ∀ u ∈ Icc 0 D.tf, ‖D.γ u i‖ ≤ (N : ℝ) ^ (3 : ℝ))
    (hg : S9.guard D i ≤ sc xr N / 4) (hvs : sc xr N ≤ sc (xVs x) N)
    (hsize : 4 * (S.card : ℝ) ≤ sc (P.κ/1000) N)
    {C : ℝ} (hC : 0 < C) (hreg : lngC_Regular D H C)
    {A L : ℝ → Finset VisitTest} (hp : lngC_FirstPick D H P t (2*C+12) S A)
    (hfinal : lngC_FinalHit P D H L i x) (hpair : ¬ lngC_PairHit P D H A L i x) :
    ∃ u ∈ Ico 0 (att D H (sc x N) i),
      (∃ l ∈ cur D H u, D.w u i l < sc (xVs x) N) ∨
      ∃ l, l ≠ i ∧ l ∉ cur D H u ∧ D.r u i l ≤ sc xb N ∧
        D.w u i l < sc (xVp x) N / logScale N := by
  by_contra! hn
  have hvt := hv.2.trans (min_le_left _ _)
  have hve := hv.2.trans (min_le_right _ _)
  have hv' : v ∈ Icc 0 D.tf := ⟨hv.1,hvt.trans ht.2⟩
  obtain ⟨hat,heq⟩ := lngC_target_prior hN hD hh hv' hve ha
  let w := att D H (sc x N) i
  have hwt : w ≤ t := ha.le.trans hvt
  have hwe : w ≤ entry D H i := ha.le.trans hve
  have hw : w ∈ Icc 0 D.tf := ⟨hat.1,hwt.trans ht.2⟩
  have hp₀ (y : ℝ) : 0 < sc y N :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  let a := sc x N / sc (P.κ/1000) N
  have ha₀ : 0 < a := div_pos (hp₀ _) (hp₀ _)
  have hcost : partI D H (fun _ => D.tf+1) (sc (xVp x) N / logScale N) w i +
      S.card * a < tot D H w i := by
    have hl := mul_le_mul_of_nonneg_right hsize ha₀.le
    have he : sc (P.κ/1000) N * a = sc x N := mul_div_cancel₀ _ (hp₀ _).ne'
    unfold lngC_NoFast at hr
    unfold w
    rw [heq]
    linarith [hp₀ x]
  obtain ⟨U,hu,hvU,hsh⟩ := lngC_target_first_shell hN hD hpad hend hh i hw hwe S hs hbox
    (fun u h => (hreg u ⟨h.1,h.2.trans hw.2⟩ i (h.2.trans hwe)).1.trans hg)
    ha₀.le hvs (fun u h l hl _ => (hn u h).1 l hl)
    (fun u h l hli hl hd => (hn u h).2 l hli hl hd) hcost
  have hport : lngC_Portion D H (min t w) (2*C+12) a U x 0 i := by
    rw [min_eq_right hwt]
    refine ⟨hi,0,⟨le_rfl,hw.1⟩,w,⟨hw.1,le_rfl⟩,hwe,le_rfl,hsh,?_⟩
    intro u h
    exact ((hreg u ⟨h.1,h.2.trans hw.2⟩ i (h.2.trans hwe)).2.2 ho x hx.1 h.2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hp₀ _).le)
  obtain ⟨τ,hτ,u,hu',hit⟩ := hp x hx U hu hvU i hport
  exact hpair ⟨⟨τ,hτ,u,hu'.2.trans (min_le_right _ _),hit⟩,hfinal⟩

end ChaosF.Proofs
