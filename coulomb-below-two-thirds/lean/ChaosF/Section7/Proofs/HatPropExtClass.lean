module

public import ChaosF.Section7.Proofs.HatPropExtMass
public import ChaosF.Section7.Proofs.ArrHatGuarded
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section7.Proofs.TclClass
public import ChaosF.Section7.Proofs.CurShiftJointLaw
public import ChaosF.Section7.Proofs.PthWorkShell

/-! # From joint tuple masses to the translated class estimate -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical
open scoped ENNReal

private lemma w2_hat_ext_shell_catalogue {F : Pred} {N q₀ m₁ : ℕ} {C₁ : ℝ} (hN : 3 ≤ N)
    (hβ : BetaRange F.E.β) (ι : Type) [Fintype ι]
    (hι : (Fintype.card ι : ℝ) ≤ (N:ℝ)^q₀) (hι' : (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N)^m₁) :
    let J := ι × {z // z ∈ shells F.E N}
    (Fintype.card J : ℝ) ≤ (N:ℝ)^(q₀+3) ∧
      (Fintype.card J : ℝ) ≤ (4 * |C₁|) * (Real.log N)^(m₁+1) := by
  have h₃ : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log N := zero_le_one.trans (tcl_log_ge_one N hN)
  have hsh := tcl_shells_card F.E N hN hβ
  have hN_sq : 4 ≤ (N:ℝ)^2 :=
    (by norm_num : (4:ℝ) ≤ 3^2).trans (pow_le_pow_left₀ (by norm_num) h₃ 2)
  have hshN : ((shells F.E N).card:ℝ) ≤ (N:ℝ)^3 := by
    calc
      _ ≤ 4 * Real.log N := hsh
      _ ≤ 4 * N := mul_le_mul_of_nonneg_left (Real.log_le_self hn) (by norm_num)
      _ ≤ (N:ℝ)^2 * N := mul_le_mul_of_nonneg_right hN_sq hn
      _ = _ := by ring
  dsimp only
  rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  refine ⟨?_, ?_⟩
  · rw [pow_add]
    exact mul_le_mul hι hshN (Nat.cast_nonneg _) (pow_nonneg hn _)
  · have hi : (Fintype.card ι:ℝ) ≤ |C₁| * (Real.log N)^m₁ :=
      hι'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hlog _))
    calc
      _ ≤ (|C₁| * (Real.log N)^m₁) * (4 * Real.log N) :=
        mul_le_mul hi hsh (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) (pow_nonneg hlog _))
      _ = _ := by rw [pow_succ]; ring

def w2_hat_ExtClass (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → ∀ (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (J₀ : Finset (Fin N)) (Q Q' : ι → Config N → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {p : Config N × (Fin (n+2) → Phase) | Q' e p.1 p.2} ∧
          (∀ X Y : Config N, (∀ i∈J₀, X i = Y i) → Q' e X = Q' e Y) ∧
          (∀ Z w (ξ : Pos), ‖ξ‖ ≤ 3 → Q e Z w → Q' e Z (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
          0 ≤ M e ∧
          (∀ Z, (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f L.I.a)
            {w | Q' e Z w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ∧
              ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
              ‖(F.E.φ t L.I.a (w 0) - F.E.φ t L.I.a (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal (M e))) →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
            ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin (n + 2) → Fin N),
              (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
              (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                (∀ i, τ i ∉ J₀) ∧ Q e Z (fun r => Z (τ r))) →
              ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
                (𝒮.card : ℝ) ≤ C * ((z / scRf N) ^ 2 * M e) * D

/-- Uniform translated class confidence after freezing the exterior colours. -/
theorem w2_hat_ext_class (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    w2_hat_ExtClass P Bs T pad Cf cf κ χ := by
  intro n a ha q₀ C₁ m₁
  obtain ⟨Cm, hCm, Nm, hmass⟩ := w2_hat_ext_mass P hP Bs T pad Cf cf κ χ hχ hκ n
  obtain ⟨Cg, hCg, mg, Ng, hguard⟩ := arr_hat_guarded P hP Bs T pad Cf cf κ χ hχ hκ (a+1) (by linarith)
  obtain ⟨Ct, hCt, mt, Nt, htrim⟩ := arr_hat_class_joint n (2*(a+1)) (by linarith)
    (q₀+3) (4*|C₁|) (m₁+1)
  obtain ⟨_, _, Nd, hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  let C := Ct * (Cm+1) + Cg * (2:ℝ)^mg
  let m := max mt mg
  refine ⟨C, by unfold C; positivity, m, Nm+Ng+Nt+Nd+3, ?_⟩
  intro F N L hN hS hout ι _ hι hι' J₀ Q Q' M hQ
  have h3 : 3 ≤ N := by omega
  have hsh (z : ℝ) (hz : z ∈ shells F.E N) := pth_work_shell_range F hS.two hS.env.beta z hz
  obtain ⟨hjoint, hmass'⟩ := hmass F N L (by omega) hS hout
  let _ := hjoint
  let J := ι × {z // z ∈ shells F.E N}
  obtain ⟨hJ, hJ'⟩ := w2_hat_ext_shell_catalogue h3 hS.env.beta ι hι hι'
  let W (e : J) (t : Fin (n+2) → Fin N) (p : arr_hat_Space N) :=
    (∀ i, t i ∉ J₀) ∧ arr_hat_event F L Bs χ (κ * e.2.1) (Q e.1 (shift p.1 p.2)) t p
  let A (e : J) := Cm * (e.2.1 / scRf N)^2 * M e.1
  have hW (e : J) : 0 ≤ A e ∧ ∀ k : ℕ, curJointLaw F N L.I.a (arr_hat_bad (W e) k) ≤
      ENNReal.ofReal ((A e)^k / (k.factorial:ℝ)) := by
    obtain ⟨hm, hj, hu, hn, hb⟩ := hQ e.1
    exact ⟨mul_nonneg (mul_nonneg hCm.le (sq_nonneg _)) hn, fun k =>
      hmass' J₀ (Q e.1) (Q' e.1) hm hj hu (M e.1) hn hb e.2.1 (hsh _ e.2.2) k⟩
  obtain ⟨G, hG, hcount⟩ :=
    htrim N (curJointLaw F N L.I.a) (by omega) J hJ hJ' W A hW
  obtain ⟨hhat, hprob, _⟩ := hdens F N L.I.a (by omega) hS
  have hoff := cur_offgood_of_joint L.I.a (a+1) P hP Bs T pad Cf cf hS hhat hprob Gᶜ hG.1.compl
    (fun Zh ξ => (Zh, ξ) ∈ G) (fun Zh ξ h => not_not.mp h) (by simpa only [neg_mul] using hG.2)
  have hg' := hguard F N L (by omega) hS hout
  have hp := (tut_log_le_p N (by omega)).2
  refine arr_hat_mono (arr_hat_inter hp hoff hg') ?_
  intro Zh ξ h
  dsimp only
  obtain ⟨Ot, ht, hcount', _⟩ := hcount (Zh, ξ) h.1
  obtain ⟨Og, hg₀, hξ, hv⟩ := h.2
  let O := Ot ∪ Og
  obtain ⟨hL1, _, hL₂⟩ := tasm_logScale N h3
  have hlog1 := tcl_log_ge_one N h3
  have hlog₀ : 0 ≤ Real.log N := zero_le_one.trans hlog1
  have hCtC : Ct ≤ Ct*(Cm+1) := le_mul_of_one_le_right hCt.le (by linarith)
  refine ⟨O, ?_, ?_⟩
  · have ht' : (Ot.card:ℝ) ≤ (Ct*(Cm+1)) * (Real.log N)^m * likelihoodScale N :=
      ht.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hCtC (pow_le_pow_right₀ hlog1 (le_max_left _ _))
          (pow_nonneg hlog₀ _) (by positivity)) (zero_le_one.trans hp))
    have hg' : (Og.card:ℝ) ≤ (Cg*(2:ℝ)^mg) * (Real.log N)^m * likelihoodScale N := by
      refine hg₀.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hp))
      calc
        Cg * logScale N ^ mg ≤ Cg * (2*Real.log N)^mg :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hL1) hL₂ mg) hCg.le
        _ = (Cg*(2:ℝ)^mg) * (Real.log N)^mg := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog1 (le_max_right _ _)) (by positivity)
    have hO : (O.card:ℝ) ≤ (Ot.card:ℝ) + (Og.card:ℝ) := by exact_mod_cast Finset.card_union_le Ot Og
    unfold C
    linarith only [hO, ht', hg']
  · intro e z hz S hS₀ hS₁ d hd
    let q : J := (e, ⟨z,hz⟩)
    have hc := hcount' q S (fun τ hτ i hi => hS₀ τ hτ i (Finset.mem_union_left _ hi))
      (fun τ hτ => by
        obtain ⟨hinj, hfine, hdJ, htest⟩ := hS₁ τ hτ
        have ho (i : Fin (n+2)) : τ i ∉ Og := fun hm =>
          hS₀ τ hτ i (Finset.mem_union_right _ hm)
        obtain ⟨hgd, hvis⟩ := hv z (hsh _ hz).2 (τ 0) (ho 0) (τ 1) (ho 1) hfine
        exact ⟨hinj, hdJ, hξ, hgd, hvis, htest⟩) d hd
    refine hc.trans ?_
    have hCmass : Ct * Cm ≤ C := by
      unfold C
      linarith [mul_nonneg hCg.le (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) mg)]
    change Ct * (Cm * (z / scRf N)^2 * M e) * d ≤ C * ((z / scRf N)^2 * M e) * d
    calc
      _ = (Ct*Cm) * ((z/scRf N)^2*M e) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCmass (mul_nonneg (sq_nonneg _) (hQ e).2.2.2.1)) (Nat.cast_nonneg _)

end ChaosF.Proofs
