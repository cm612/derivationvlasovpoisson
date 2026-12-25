module

public import ChaosF.Section7.Proofs.HatErrC
public import ChaosF.Section7.Proofs.HatErrD1
public import ChaosF.Section7.Proofs.HatErrD2
public import ChaosF.Section7.Proofs.HatErrD4
public import ChaosF.Section7.Proofs.HatErrD5
public import ChaosF.Section7.Proofs.HatErrD6

/-! # hat_error pieces (see hatbrief): the offset against `J^s` (job H6, assembly) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- (2)-(3) Duhamel and split: the offset against `J^s`.  The constant and the threshold of the near sum depend on the list constants and on `N`
(through `logScale`), as for `AlongList`; the threshold `Lm` is any number above `K2 * logScale^m`. -/
theorem hte_eJ (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (c₀ Cl : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ K2 : ℝ, 0 < K2 ∧ ∃ m N₀ : ℕ, ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
      (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ c Λ Λ₁ : ℝ) (Zh : Config N) (ξ : Fin N → Pos),
      0 < c → N₀ ≤ N → (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) → L.Outer →
      PathData F L Z U χ κ c₀ c (Cl * logScale N ^ ml) Λ Λ₁ m₁ S₀ S → (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ →
      U = Uhat F L χ Zh (Z L.I.a) → ∀ Lm : ℝ, K2 * logScale N ^ m ≤ Lm → ∀ i ∈ S, ∀ back,
        ‖hteE F L Z i - jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i‖ ≤
          K2 * (hteNear F L back Z S₀ Lm i + matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i +
            ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i) := by
  by_cases hCf : 0 < Cf
  swap
  · refine ⟨1, one_pos, 0, 0, fun {N} F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN hS hOut hD hξ hZa hU Lm hLm i hi back => ?_⟩
    exact absurd (hS false).env.data.C_pos hCf
  obtain ⟨KB, hKB, NB, hB⟩ := hte_pair_in pad Cf cf hCf χ hχ
  obtain ⟨NR, hNR⟩ := hte_rel_half c₀ hc₀
  obtain ⟨NE, hNE⟩ := hte_eventually_pow (1 / 5) (by norm_num) 16
  refine ⟨KB + 2 * Cf + 2, by linarith, 0, max NB (max NR NE), ?_⟩
  intro N F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN hS hOut hD hξ hZa hU Lm hLm i hi back
  have hK2 : 1 ≤ KB + 2 * Cf + 2 := by linarith
  have hLm2 : 2 ≤ Lm := by
    rw [pow_zero, mul_one] at hLm
    linarith
  have hNB : NB ≤ N := le_trans (le_max_left _ _) hN
  have hNR' : NR ≤ N := le_trans ((le_max_left NR NE).trans (le_max_right NB _)) hN
  have hNE' : NE ≤ N := le_trans ((le_max_right NR NE).trans (le_max_right NB _)) hN
  -- the setup, the scales and the list facts
  have hsf := hS false
  have hE := hsf.env
  have hN2 : 2 ≤ N := hsf.two
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsol := hD.sol
  have hok := hD.ok
  have hOut' := hOut
  unfold Restart.Outer at hOut'
  obtain ⟨hOh, hOd, -, -⟩ := hOut'
  have hh : 0 < L.I.h := by
    rw [hOh]
    exact powScale_pos _ (by omega)
  have hlen : L.I.b - L.I.a ≤ L.I.h := hok.len
  have hab : L.I.a ≤ L.I.b := hok.order
  have ha : 0 ≤ L.I.a := hsf.ok.start.trans hok.start
  have hbT : L.I.b ≤ F.E.T := hok.suffix.trans (hok.stop.trans (by simpa [hsf.time] using hsf.ok.stop))
  have hI : L.I.InTime F.E.T := ⟨ha, hab, hbT, hlen⟩
  have hsc : L.I.Scales := Or.inr (Or.inl ⟨hOh, hOd⟩)
  have hε0 : 0 < F.E.ε N := by
    unfold Env.ε coreRadius
    exact Real.rpow_pos_of_pos hN0 _
  have hεr : F.E.ε N ≤ rr L / 16 := by
    obtain ⟨hb1, hb2⟩ := hE.beta
    have := hte_eps_le F.E.β hb1 hN1 (hNE N hNE')
    unfold rr
    rw [hOh]
    exact this
  have hrr : 0 < rr L := by
    unfold rr
    rw [hOh]
    exact div_pos (hte_dPlus_pos (by omega)) (by linarith [hte_scLam_ge_one hN1])
  have hrle : rr L ≤ dPlus L.I.h N := by
    unfold rr
    rw [hOh]
    exact hte_rr_le hN1
  have hr2 : rr L ≤ 2 * dPlus L.I.h N := by
    have := hte_dPlus_pos (N := N) (by omega)
    rw [hOh] at hrle ⊢
    linarith
  have hd : 0 < L.I.d := by
    rw [hOd]
    exact powScale_pos _ (by omega)
  have hdd : L.I.d ≤ dPlus L.I.h N := by
    rw [hOd, hOh]
    exact hte_scd1_le hN1
  -- the list: `S ⊆ S₀`, speeds, relative comparisons, contacts
  have hS0 : S ⊆ S₀ := (hD.tests back).sub
  have hS0i : i ∈ S₀ := hS0 hi
  have hcl : ∀ j ∈ S₀, L.I.comp Z j ⊆ S₀ := hD.list.contact.list.closed
  -- the three pieces of the bound
  have hid := hte_id F L Z χ hχ hE hsol hN2 hI hh hlen hε0 hrr i back
  have hmean := hte_mean F L Z hE hsol hI hh hlen i back
  rw [hte_sum_split S₀ i hS0i] at hid
  have hfoot : ∀ l ∈ S₀.erase i, ∫ u in L.I.a..L.I.b, charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1‖ ≤
      KB * ((if L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) ≤ Lm * rr L then
            bn F L back (Z (L.I.from' back)) S₀ i l else 0) +
          L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) *
            (dvv F L Z i + dvv F L Z l))) := by
    intro l hl
    obtain ⟨hne, hlS⟩ := Finset.mem_erase.1 hl
    have hrel : ∀ u ∈ Icc L.I.a L.I.b, ‖((Z u i).1 - (Z u l).1) -
        ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ ≤
          max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖ / 2 := fun u hu =>
      (hD.list.relative back i hS0i l hlS (Ne.symm hne) u hu).trans
        (hte_half_mul _ _ (hNR N hNR') (le_trans hε0.le (le_max_left _ _)))
    exact hB F L Z S₀ back i l hNB hN2 hE hsol hI hh hlen hsc hε0 hεr hrr hrle hS0i hlS (Ne.symm hne)
      ((hD.list.prices back).speed i hS0i) ((hD.list.prices back).speed l hlS) hrel Lm hLm2
  have hX0 : 0 ≤ ∑ l ∈ S₀.erase i, L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) *
      (dvv F L Z i + dvv F L Z l) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hte_Bker_nonneg F L back (rr L) _ _ hh.le hab)
      (add_nonneg (hte_dvv_nonneg F L Z i) (hte_dvv_nonneg F L Z l))
  have hmatT : L.I.h ^ 2 * dvv F L Z i ≤ matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i := by
    unfold matT
    rw [mul_add]
    linarith [mul_nonneg (sq_nonneg L.I.h) hX0]
  have hmT0 : 0 ≤ matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i :=
    le_trans (mul_nonneg (sq_nonneg _) (hte_dvv_nonneg F L Z i)) hmatT
  have hNear0 : 0 ≤ hteNear F L back Z S₀ Lm i := by
    unfold hteNear
    exact Finset.sum_nonneg fun l _ => hte_bn_nonneg F L back _ S₀ i l
  -- the list part: pairs in `S₀.erase i`
  have hite : ∑ l ∈ S₀.erase i, (if L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) ≤ Lm * rr L then
      bn F L back (Z (L.I.from' back)) S₀ i l else 0) = hteNear F L back Z S₀ Lm i := by
    unfold hteNear
    rw [Finset.sum_filter]
  have hCsum : ∑ l ∈ S₀.erase i, L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) *
      (dvv F L Z i + dvv F L Z l)) ≤ matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i := by
    unfold matT
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith [hte_dvv_nonneg F L Z i]
  have hA1 := Finset.sum_le_sum hfoot
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hA1
  have hA1' := mul_le_mul_of_nonneg_left (add_le_add hite.le hCsum) hKB.le
  -- the omitted part: pairs in `S₀ᶜ`
  have hA2 : ∑ l ∈ S₀ᶜ, ∫ u in L.I.a..L.I.b, charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1‖ =
      L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ i := by
    unfold Step.miss
    rw [hte_compl_erase S₀ i hS0i]
    refine Finset.sum_congr rfl fun l hl => ?_
    exact hte_pair_out F L Z χ hχ hab hd hdd hrr hr2 back i l
      (hte_contact_far L.I Z S₀ hcl i hS0i l (Finset.mem_compl.1 hl))
      (fun u hu => hD.annulus back i hi l (Finset.mem_compl.1 hl) u hu)
  -- the mean field
  have h2c : 0 ≤ 2 * Cf := by linarith
  have hE2 : 2 * Cf * L.I.h ^ 2 * dvv F L Z i ≤
      2 * Cf * matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i := by
    have e : 2 * Cf * L.I.h ^ 2 * dvv F L Z i = 2 * Cf * (L.I.h ^ 2 * dvv F L Z i) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hmatT h2c
  -- the sum over both directions of the omitted part
  have hsum2 : L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ i ≤
      ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i :=
    Finset.single_le_sum (f := fun back' : Bool => L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i)
      (fun b _ => hte_miss_nonneg F L Z _ b S₀ i hab) (Finset.mem_univ back)
  have hmb0 : 0 ≤ L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ i :=
    hte_miss_nonneg F L Z _ back S₀ i hab
  have hK21 : 1 ≤ KB + 2 * Cf + 2 := hK2
  have hS0' : 0 ≤ ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i :=
    le_trans hmb0 hsum2
  have T1 : 0 ≤ ((KB + 2 * Cf + 2) - KB) * hteNear F L back Z S₀ Lm i :=
    mul_nonneg (by linarith) hNear0
  have T2 : 0 ≤ ((KB + 2 * Cf + 2) - KB - 2 * Cf) *
      matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i := mul_nonneg (by linarith) hmT0
  have T3 : 0 ≤ ((KB + 2 * Cf + 2) - 1) * L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ i :=
    mul_nonneg (by linarith) hmb0
  have T4 : 0 ≤ (KB + 2 * Cf + 2) * (∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i -
      L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ i) :=
    mul_nonneg (by linarith) (sub_nonneg.2 hsum2)
  linarith [hid, hA1, hA1', hA2, hmean, hE2, T1, T2, T3, T4]

end S7

end ChaosF
