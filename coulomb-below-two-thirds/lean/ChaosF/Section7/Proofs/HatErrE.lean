module

public import ChaosF.Section7.Proofs.HatErrD
public import ChaosF.Section7.Proofs.HatErrG2
public import ChaosF.Section7.Proofs.HatErrG3
public import ChaosF.Section7.Proofs.HatErrE3
public import ChaosF.Section7.Proofs.HatErrE4
public import ChaosF.Section7.Proofs.HatErrE5
public import ChaosF.Section7.Proofs.HatErrE6

/-! # hat_error pieces (see hatbrief): the hat comparison (4)-(5) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- (4)-(5) The hat comparison of `J^s` with the coarse `J_a`, with the same constants and threshold as `hte_eJ`. -/
theorem hte_hat (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (c₀ Cl : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ K4 : ℝ, 0 < K4 ∧ ∃ m N₀ : ℕ, ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
      (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ c Λ Λ₁ : ℝ) (Zh : Config N) (ξ : Fin N → Pos),
      0 < c → N₀ ≤ N → (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) → L.Outer →
      PathData F L Z U χ κ c₀ c (Cl * logScale N ^ ml) Λ Λ₁ m₁ S₀ S → (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ →
      U = Uhat F L χ Zh (Z L.I.a) → ∀ Lm : ℝ, K4 * logScale N ^ m ≤ Lm → ∀ i ∈ S, ∀ back,
        ‖jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i - jimp F L χ L.I.a Zh i‖ ≤
          K4 * (Drow F L back (Z (L.I.from' back)) i + L.I.h * scRf N + hteNear F L back Z S₀ Lm i +
            matT F L back (Z (L.I.from' back)) (rr L) S₀ (dvv F L Z) i +
            ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i) := by
  obtain ⟨K3, hK3, N3, h3⟩ := hte_E3 P Bs T pad Cf cf χ hχ c₀ Cl hc₀ ml m₁
  obtain ⟨K4, hK4, N4, h4⟩ := hte_E4 P Bs T pad Cf cf χ hχ c₀ Cl hc₀ ml m₁
  obtain ⟨K5, hK5, N5, h5⟩ := hte_E5 P Bs T pad Cf cf χ hχ c₀ Cl hc₀ ml m₁
  obtain ⟨K6, hK6, N6, h6⟩ := hte_E6 P Bs T pad Cf cf χ hχ c₀ Cl hc₀ ml m₁
  obtain ⟨NE, hNE⟩ := hte_eventually_pow (1 / 5) (by norm_num) 16
  obtain ⟨NS3, hNS3⟩ := hte_scale_eventually K3
  obtain ⟨NS4, hNS4⟩ := hte_scale_eventually K4
  obtain ⟨NS5, hNS5⟩ := hte_scale_eventually K5
  obtain ⟨NN, hNN3, hNN4, hNN5, hNN6, hNNE, hNNS4, hNNS5, hNNS3⟩ : ∃ NN : ℕ, N3 ≤ NN ∧ N4 ≤ NN ∧ N5 ≤ NN ∧
      N6 ≤ NN ∧ NE ≤ NN ∧ NS4 ≤ NN ∧ NS5 ≤ NN ∧ NS3 ≤ NN :=
    ⟨N3 + N4 + N5 + N6 + NE + NS4 + NS5 + NS3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨K3 + K4 + K5 + K6, by linarith, 0, NN, ?_⟩
  intro N F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN hS hOut hD hξ hZa hU Lm hLm i hi back
  have hN3 : N3 ≤ N := le_trans hNN3 hN
  have hN4 : N4 ≤ N := le_trans hNN4 hN
  have hN5 : N5 ≤ N := le_trans hNN5 hN
  have hN6 : N6 ≤ N := le_trans hNN6 hN
  have hNE' : NE ≤ N := le_trans hNNE hN
  have hNS4' : NS4 ≤ N := le_trans hNNS4 hN
  have hNS5' : NS5 ≤ N := le_trans hNNS5 hN
  -- the setup and the side facts of the step
  have hsf := hS false
  have hE := hsf.env
  have hN2 : 2 ≤ N := hsf.two
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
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
  have hε0 : 0 < F.E.ε N := by
    unfold Env.ε coreRadius
    exact Real.rpow_pos_of_pos hN0 _
  have hrr : 0 < rr L := by
    unfold rr
    rw [hOh]
    exact div_pos (hte_dPlus_pos (by omega)) (by linarith [hte_scLam_ge_one hN1])
  have hrr0 : 0 ≤ rr L := hrr.le
  have hd : 0 < L.I.d := by
    rw [hOd]
    exact powScale_pos _ (by omega)
  have hdd : L.I.d ≤ dPlus L.I.h N := by
    rw [hOd, hOh]
    exact hte_scd1_le hN1
  have hrle : rr L ≤ dPlus L.I.h N := by
    unfold rr
    rw [hOh]
    exact hte_rr_le hN1
  have hεr : F.E.ε N ≤ rr L / 16 := by
    obtain ⟨hb1, -⟩ := hE.beta
    have := hte_eps_le F.E.β hb1 hN1 (hNE N hNE')
    unfold rr
    rw [hOh]
    exact this
  have hh1 : L.I.h ≤ 1 := by
    rw [hOh]
    unfold sch1 powScale
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1)
    unfold eta
    norm_num
  have hscE3 : K3 * scRf N ≤ rr L := by
    unfold rr
    rw [hOh]
    exact hNS3 N (le_trans hNNS3 hN)
  have hscE4 : K4 * scRf N ≤ rr L := by
    unfold rr
    rw [hOh]
    exact hNS4 N hNS4'
  have hscE5 : K5 * scRf N ≤ rr L := by
    unfold rr
    rw [hOh]
    exact hNS5 N hNS5'
  have hS0 : S ⊆ S₀ := (hD.tests back).sub
  have hS0i : i ∈ S₀ := hS0 hi
  -- nonnegativity of the terms
  have hRh : 0 ≤ scRf N := hte_g_scRf_nonneg N
  have hNear0 : 0 ≤ hteNear F L back Z S₀ Lm i := by
    unfold hteNear
    exact Finset.sum_nonneg fun l _ => hte_bn_nonneg F L back _ S₀ i l
  have hMiss0 : ∀ bk : Bool, 0 ≤ L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) bk S₀ i :=
    fun bk => hte_miss_nonneg F L Z _ bk S₀ i hab
  have hMsplit : ∑ bk : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) bk S₀ i =
      L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) true S₀ i +
        L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) false S₀ i :=
    Fintype.sum_bool _
  have hDr0 : ∀ bk : Bool, 0 ≤ Drow F L bk (Z (L.I.from' bk)) i := fun bk => by
    unfold Drow
    refine mul_nonneg (mul_nonneg hRh (hte_charge_nonneg N)) (Finset.sum_nonneg fun l _ =>
      intervalIntegral.integral_nonneg hab fun u _ => inv_nonneg.2 (pow_nonneg ?_ 3))
    have := norm_nonneg (F.rel (L.I.from' bk) (Z (L.I.from' bk)) i l u).1
    linarith
  have hK : 0 < K3 + K4 + K5 + K6 := by linarith
  rw [hMsplit]
  cases back
  · -- the value `back = false`: the direct estimate (E3)
    have e3 := h3 F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN3 hS hOut hD hξ hZa hU hI hh hh1 hε0 hεr hrr hscE3 i hi
    have hX0 : 0 ≤ Drow F L false (Z (L.I.from' false)) i + L.I.h * scRf N :=
      add_nonneg (hDr0 false) (mul_nonneg hh.le hRh)
    have hY0 : 0 ≤ hteNear F L false Z S₀ Lm i + matT F L false (Z (L.I.from' false)) (rr L) S₀ (dvv F L Z) i +
        (L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) true S₀ i +
          L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) false S₀ i) :=
      add_nonneg (add_nonneg hNear0 (le_trans (mul_nonneg (sq_nonneg _) (hte_dvv_nonneg F L Z i))
        ((hte_g_matT_ge F L Z false (Z (L.I.from' false)) S₀ i hh hab).1)))
        (add_nonneg (hMiss0 true) (hMiss0 false))
    have A1 := mul_le_mul_of_nonneg_right (show K3 ≤ K3 + K4 + K5 + K6 by linarith) hX0
    have A2 := mul_le_mul_of_nonneg_left (show (Drow F L false (Z (L.I.from' false)) i + L.I.h * scRf N) +
        (hteNear F L false Z S₀ Lm i + matT F L false (Z (L.I.from' false)) (rr L) S₀ (dvv F L Z) i +
        (L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) true S₀ i +
          L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) false S₀ i)) ≥
        (Drow F L false (Z (L.I.from' false)) i + L.I.h * scRf N) from by linarith) hK.le
    linarith [e3, A1, A2]
  · -- the value `back = true`: pairs through the coarse array `Z a` and the shift
    have hsT : L.I.from' true ∈ Icc L.I.a L.I.b := by simp [Step.from', hab]
    have hJ := hte_g_jdiff F L χ hχ hE hI hh hlen hε0 hrr (L.I.from' true) hsT (Z (L.I.from' true)) Zh i
    rw [hte_sum_split S₀ i hS0i] at hJ
    -- the list pairs `l ∈ S₀ \ {i}`
    have hfoot : ∀ l ∈ S₀.erase i,
        (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1 -
            outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1‖) ≤
          K4 * (L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) * L.I.Bker F.E true (rr L) (Z (L.I.from' true) i) (Z (L.I.from' true) l)) +
          K4 * (scRf N * charge N * ∫ u in L.I.a..L.I.b, ((rr L + ‖(F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1‖) ^ 3)⁻¹) := by
      intro l hl
      obtain ⟨hne, hlS⟩ := Finset.mem_erase.1 hl
      obtain ⟨ea, eb⟩ := h4 F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN4 hS hOut hD hξ hZa hU hI hh hh1 hε0 hεr hrr hscE4 i hi l hlS hne
      have hT := hte_g_pair_tri F L χ hχ hE hI hε0 hrr (L.I.from' true) hsT (Z (L.I.from' true)) (Z L.I.a) Zh i l
      linarith
    have hP0 := Finset.sum_le_sum hfoot
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hP0
    have hAs := hte_g_matT_sum F L Z true (Z (L.I.from' true)) S₀ i K4 hK4.le
    have hSh := hte_g_drow_sub F L true (Z (L.I.from' true)) i (S₀.erase i)
      (Finset.erase_subset_erase i (Finset.subset_univ _)) hrr0 hab
    have hSh' := mul_le_mul_of_nonneg_left hSh hK4.le
    -- the omitted pairs `l ∈ S₀ᶜ`
    have hfoot5 : ∀ l ∈ S₀ᶜ,
        (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1 -
            outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1‖) ≤
          K5 * ((∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖) +
            (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) +
            scRf N * charge N * ∫ u in L.I.a..L.I.b, ((rr L + ‖(F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1‖) ^ 3)⁻¹) := by
      intro l hl
      have hlS : l ∉ S₀ := Finset.mem_compl.1 hl
      have hne : l ≠ i := by
        intro h
        exact hlS (by rw [h]; exact hS0i)
      exact h5 F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN5 hS hOut hD hξ hZa hU hI hh hh1 hε0 hεr hrr hrle hd hdd hscE5 i hi l hlS hne
    have hQ0 := Finset.sum_le_sum hfoot5
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hQ0
    have hMt : L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) true S₀ i =
        ∑ l ∈ S₀ᶜ, ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
          outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖ := by
      unfold Step.miss
      rw [hte_compl_erase S₀ i hS0i]
    have hMf : L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) false S₀ i =
        ∑ l ∈ S₀ᶜ, ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
          outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖ := by
      unfold Step.miss
      rw [hte_compl_erase S₀ i hS0i]
    have hCsub : S₀ᶜ ⊆ Finset.univ.erase i := by
      intro l hl
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h
      exact (Finset.mem_compl.1 hl) (by rw [h]; exact hS0i)
    have hC := hte_g_drow_sub F L true (Z (L.I.from' true)) i S₀ᶜ hCsub hrr0 hab
    have hQ : ∑ l ∈ S₀ᶜ, (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1 -
            outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1‖) ≤
          K5 * (L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) true S₀ i +
            L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) false S₀ i + Drow F L true (Z (L.I.from' true)) i) := by
      have h1 := mul_le_mul_of_nonneg_left (show
          (∑ l ∈ S₀ᶜ, ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖) +
            (∑ l ∈ S₀ᶜ, ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) +
            ∑ l ∈ S₀ᶜ, scRf N * charge N * ∫ u in L.I.a..L.I.b, ((rr L + ‖(F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1‖) ^ 3)⁻¹ ≤
          L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) true S₀ i +
            L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) false S₀ i + Drow F L true (Z (L.I.from' true)) i by
          rw [← hMt, ← hMf]; linarith) hK5.le
      linarith [hQ0, h1]
    -- the mean field
    have hmean := hte_g_E_tri F L χ hE hI (L.I.from' true) hsT (Z (L.I.from' true)) (Z L.I.a) Zh i
    obtain ⟨m1, m2⟩ := h6 F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN6 hS hOut hD hξ hZa hU hI hh hh1 i hi
    have hmT := hte_g_matT_ge F L Z true (Z (L.I.from' true)) S₀ i hh hab
    have hE6a : K6 * (L.I.h ^ 2 * dvv F L Z i) ≤ K6 * matT F L true (Z (L.I.from' true)) (rr L) S₀ (dvv F L Z) i :=
      mul_le_mul_of_nonneg_left hmT.1 hK6.le
    -- the constants
    have hmT0 := hmT.2
    have hDr := hDr0 true
    have hMt0 := hMiss0 true
    have hMf0 := hMiss0 false
    have hc1 := mul_le_mul_of_nonneg_right (show K4 + K6 ≤ K3 + K4 + K5 + K6 by linarith) hmT0
    have hc2 := mul_le_mul_of_nonneg_right (show K4 + K5 ≤ K3 + K4 + K5 + K6 by linarith) hDr
    have hc3 := mul_le_mul_of_nonneg_right (show K5 ≤ K3 + K4 + K5 + K6 by linarith)
      (show 0 ≤ L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) true S₀ i +
          L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) false S₀ i
        from by linarith)
    have hc5 := mul_le_mul_of_nonneg_right (show K6 ≤ K3 + K4 + K5 + K6 by linarith)
      (mul_nonneg hh.le hRh)
    have hc6 := mul_nonneg hK.le hNear0
    linarith [hJ, hP0, hAs, hSh', hQ, hmean, m1, m2, hE6a, hc1, hc2, hc3, hc5, hc6]

end S7

end ChaosF
