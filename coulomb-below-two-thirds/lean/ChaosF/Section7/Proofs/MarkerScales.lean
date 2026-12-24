module

public import ChaosF.Section7.SignedDefs
public import RepulsiveChaos.Restart.Pure.Canon
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace ChaosF.S7

open S6

noncomputable def markerCount (N : ℕ) (a' h' : ℝ) : ℝ :=
  N * ff N * (N * h' * scRf N ^ 2) * (a' / scTau N) + likelihoodScale N

noncomputable def markerOther (N : ℕ) (h' : ℝ) : ℝ :=
  N * ff N * (N * h' * scRf N ^ 2) *
    (scTau N ^ 2 * ff N * (N * h' * scRf N ^ 2)) + likelihoodScale N

noncomputable def markerLoss (N : ℕ) (h' : ℝ) : ℝ :=
  gz 16 N * (scRho N / scRf N)^8 + scRf N/scBf N + h'^2

set_option maxHeartbeats 1000000 in
theorem marker_raw_rates {P : Prof} {N : ℕ} {a₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ}
    {t₁ t₂ a' h' α h₀ β : ℝ} (hN : 1 ≤ N)
    (hcase : MarkCase P N a₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) (hβ : BetaRange β) :
    let B := likelihoodScale N*h₀
    markerCount N a' h' * (jStar N * markerLoss N h') / B ≤ 6*(N:ℝ)^(-0.163379:ℝ) ∧
    markerCount N a' h' * (α^2*(charge N^2/scRf N^2)) / B^2 ≤ 2*(N:ℝ)^(-0.100374:ℝ) ∧
    α * (charge N/coreRadius β N) / B ≤ (N:ℝ)^(-0.100435:ℝ) ∧
    markerOther N h' * (jStar N * (scRf N/scRho N)) / B ≤ 2*(N:ℝ)^(-0.203517:ℝ) := by
  let x : ℝ := N
  have hx : 1 ≤ x := by
    change (1:ℝ) ≤ (N:ℝ)
    exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hmono (a b : ℝ) (h : a ≤ b) : x^a ≤ x^b := Real.rpow_le_rpow_of_exponent_le hx h
  have hc : charge N = x^(-1:ℝ) := by simp [charge,x,Real.rpow_neg_one]
  have hR : scRf N = x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hρ : scRho N = x^(-0.565751:ℝ) := by norm_num [scRho,powScale,eta,x]
  have hτ : scTau N = x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
  have hH : scH N = x^(-0.260880:ℝ) := by norm_num [scH,powScale,eta,x]
  have h₁ : sch1 N = x^(-0.219583:ℝ) := by norm_num [sch1,powScale,eta,x]
  have hp : likelihoodScale N = x^(0.100315:ℝ) := by norm_num [likelihoodScale,eta,x]
  have hb : scBf N = x^(-0.09:ℝ) := by norm_num [scBf,powScale,eta,x]
  have hgz : gz 16 N = x^(0.00000032:ℝ) := by norm_num [gz,eta,x]
  have hM : hMark N = x^(-0.204288:ℝ) := by
    unfold hMark
    rw [h₁,show powScale 15295 N = x^(0.015295:ℝ) by norm_num [powScale,eta,x],
      ← Real.rpow_add hx0]
    norm_num
  have hff : ff N = x^(-0.104032:ℝ) := by
    change x * scTau N * scRf N^2 = _
    rw [← Real.rpow_one x,hτ,hR,← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0,← Real.rpow_add hx0]
    norm_num
  have hq : charge N/coreRadius β N ≤ x^(-0.261:ℝ) := by
    rw [hc,coreRadius,← Real.rpow_sub hx0]
    exact hmono _ _ (by linarith [hβ.2])
  have hr (ha hh hα htarget : ℝ)
      (ha' : a' = x^ha) (hh' : h' = x^hh) (hα' : α = x^hα) (htarget' : likelihoodScale N*h₀ = x^htarget)
      (hmean₁ : 1-0.104032+(1+hh-1.003838)+(ha+0.100194)-0.561913-0.51065568-htarget ≤ -0.163379)
      (hmean₂ : 1-0.104032+(1+hh-1.003838)+(ha+0.100194)-0.561913-0.411919-htarget ≤ -0.163379)
      (hmean₃ : 1-0.104032+(1+hh-1.003838)+(ha+0.100194)-0.561913+2*hh-htarget ≤ -0.163379)
      (hmean₄ : 0.100315-0.561913-0.51065568-htarget ≤ -0.163379)
      (hmean₅ : 0.100315-0.561913-0.411919-htarget ≤ -0.163379)
      (hmean₆ : 0.100315-0.561913+2*hh-htarget ≤ -0.163379)
      (hvar₁ : 1-0.104032+(1+hh-1.003838)+(ha+0.100194)+(2*hα-0.996162)-2*htarget ≤ -0.100374)
      (hvar₂ : 0.100315+(2*hα-0.996162)-2*htarget ≤ -0.100374)
      (hcap : hα-0.261-htarget ≤ -0.100435)
      (hprice₁ : 1-2*0.104032+2*(1+hh-1.003838)-2*0.100194-0.498081-htarget ≤ -0.203517)
      (hprice₂ : 0.100315-0.498081-htarget ≤ -0.203517) :
      let B := likelihoodScale N*h₀
      markerCount N a' h' * (jStar N * markerLoss N h') / B ≤ 6*x^(-0.163379:ℝ) ∧
      markerCount N a' h' * (α^2*(charge N^2/scRf N^2)) / B^2 ≤ 2*x^(-0.100374:ℝ) ∧
      α * (charge N/coreRadius β N) / B ≤ x^(-0.100435:ℝ) ∧
      markerOther N h' * (jStar N * (scRf N/scRho N)) / B ≤ 2*x^(-0.203517:ℝ) := by
    dsimp only
    have hj : jStar N = x^(-0.561913:ℝ) := by
      rw [jStar,hc,hρ,hR,← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0,← Real.rpow_sub hx0]
      norm_num
    have hl₁ : gz 16 N * (scRho N / scRf N)^8 = x^(-0.51065568:ℝ) := by
      rw [hgz,hρ,hR,← Real.rpow_sub hx0,← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
      norm_num
    have hl₂ : scRf N/scBf N = x^(-0.411919:ℝ) := by
      rw [hR,hb,← Real.rpow_sub hx0]; norm_num
    have hqr : charge N^2/scRf N^2 = x^(-0.996162:ℝ) := by
      rw [hc,hR,←Real.rpow_mul_natCast hx0.le,←Real.rpow_mul_natCast hx0.le,←Real.rpow_sub hx0]
      norm_num
    have hjr : jStar N * (scRf N/scRho N) = x^(-0.498081:ℝ) := by
      rw [hj,hR,hρ,← Real.rpow_sub hx0,←Real.rpow_add hx0]; norm_num
    have hnff : (N:ℝ) * ff N = x^(1-0.104032:ℝ) := by
      rw [hff]
      change x*x^(-0.104032:ℝ) = _
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]
      congr 1 <;> ring
    have hreach : (N:ℝ)*h'*scRf N^2 = x^(1+hh-1.003838) := by
      rw [hh',hR]
      change x*x^hh*(x^(-0.501919:ℝ))^2 = _
      nth_rw 1 [← Real.rpow_one x]
      simp only [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
      congr 1 <;> ring
    let k := 1-0.104032+(1+hh-1.003838)+(ha+0.100194)
    have hcount : markerCount N a' h' = x^k + x^(0.100315:ℝ) := by
      unfold markerCount
      rw [hnff,hreach,ha',hp,hτ]
      simp only [← Real.rpow_sub hx0,← Real.rpow_add hx0]
      congr 2 <;> dsimp [k] <;> ring
    have hother : markerOther N h' =
        x^(1-2*0.104032+2*(1+hh-1.003838)-2*0.100194) + x^(0.100315:ℝ) := by
      unfold markerOther
      rw [hnff,hreach,hff,hp,hτ]
      simp only [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
      congr 2 <;> ring
    rw [htarget']
    refine ⟨?_,?_,?_,?_⟩
    · unfold markerLoss
      rw [hcount,hj,hl₁,hl₂,hh']
      simp only [← Real.rpow_mul_natCast hx0.le, mul_add,add_mul, add_div,
        ← Real.rpow_add hx0, ← Real.rpow_sub hx0]
      have l₁ := hmono (k+(-0.561913 + -0.51065568)-htarget) (-0.163379) (by dsimp [k]; linarith [hmean₁])
      have l₂ := hmono (k+(-0.561913 + -0.411919)-htarget) (-0.163379) (by dsimp [k]; linarith [hmean₂])
      have l₃ := hmono (k+(-0.561913+hh*2)-htarget) (-0.163379) (by dsimp [k]; linarith [hmean₃])
      have l₄ := hmono (0.100315+(-0.561913 + -0.51065568)-htarget) (-0.163379) (by linarith [hmean₄])
      have l₅ := hmono (0.100315+(-0.561913 + -0.411919)-htarget) (-0.163379) (by linarith [hmean₅])
      have l₆ := hmono (0.100315+(-0.561913+hh*2)-htarget) (-0.163379) (by linarith [hmean₆])
      norm_num at l₁ l₂ l₃ l₄ l₅ l₆ ⊢
      linarith
    · rw [hcount,hα',hqr]
      simp only [← Real.rpow_mul_natCast hx0.le, add_mul, add_div,
        ← Real.rpow_add hx0, ← Real.rpow_sub hx0]
      have l₁ := hmono (k+(hα*2 + -0.996162)-htarget*2) (-0.100374) (by dsimp [k]; linarith [hvar₁])
      have l₂ := hmono (0.100315+(hα*2 + -0.996162)-htarget*2) (-0.100374) (by linarith [hvar₂])
      norm_num at l₁ l₂ ⊢
      linarith
    · rw [hα']
      calc
        _ ≤ x^hα*x^(-0.261:ℝ)/x^htarget := by gcongr
        _ = x^(hα-0.261-htarget) := by rw [←Real.rpow_add hx0,←Real.rpow_sub hx0]; congr 1 <;> ring
        _ ≤ _ := hmono _ _ hcap
    · rw [hother,hjr]
      simp only [add_mul, add_div, ← Real.rpow_add hx0, ← Real.rpow_sub hx0]
      have l₁ := hmono (1-2*0.104032+2*(1+hh-1.003838)-2*0.100194 + -0.498081-htarget)
        (-0.203517) (by linarith [hprice₁])
      have l₂ := hmono _ _ hprice₂
      norm_num at l₁ l₂ ⊢
      linarith
  have hp₁ : likelihoodScale N * sch1 N = x^(-0.119268:ℝ) := by
    rw [hp,h₁,←Real.rpow_add hx0]; norm_num
  have hpτ : likelihoodScale N * scTau N = x^(0.000121:ℝ) := by
    rw [hp,hτ,←Real.rpow_add hx0]; norm_num
  have hpH : likelihoodScale N * scH N = x^(-0.160565:ℝ) := by
    rw [hp,hH,←Real.rpow_add hx0]; norm_num
  have hα : sch1 N / hMark N = x^(-0.015295:ℝ) := by
    rw [h₁,hM,← Real.rpow_sub hx0]; norm_num
  have hOne : (1:ℝ) = x^(0:ℝ) := (Real.rpow_zero x).symm
  cases hcase
  · exact hr _ _ _ _ hτ hM hα hp₁ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact hr _ _ _ _ h₁ hM hOne hp₁ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact hr _ _ _ _ hτ hM hOne hpτ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact hr _ _ _ _ h₁ hH hOne hpH (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact hr _ _ _ _ hH hH hOne hpH (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

/-- Absorb the logarithmic factors before taking square roots; the tight
variance margin comes from the outer suffix case. -/
theorem marker_concrete_scales (K₁ K₂ K₃ K₄ : ℝ) (m₁ m₂ m₃ m₄ : ℕ)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (P : Prof) (a₀ θ s : ℝ) (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ β : ℝ),
      MarkCase P N a₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀ → BetaRange β →
      let B := likelihoodScale N*h₀
      (K₁*logScale N^m₁)*(markerCount N a' h' * (jStar N * markerLoss N h')) / B ≤ (N:ℝ)^(-0.15:ℝ) ∧
      (K₂*logScale N^m₂)*(markerCount N a' h' * (α^2*(charge N^2/scRf N^2))) / B^2 ≤ (N:ℝ)^(-0.10037:ℝ) ∧
      (K₃*logScale N^m₃)*(α * (charge N/coreRadius β N)) / B ≤ (N:ℝ)^(-0.10042:ℝ) ∧
      (K₄*logScale N^m₄)*(markerOther N h' * (jStar N * (scRf N/scRho N))) / B ≤ (N:ℝ)^(-0.20:ℝ) := by
  obtain ⟨N₁,h₁⟩ := RepulsiveChaos.polylog_le_rpow 0.013379 (6*K₁) (by norm_num) m₁ (by positivity)
  obtain ⟨N₂,h₂⟩ := RepulsiveChaos.polylog_le_rpow 0.000004 (2*K₂) (by norm_num) m₂ (by positivity)
  obtain ⟨N₃,h₃⟩ := RepulsiveChaos.polylog_le_rpow 0.000015 K₃ (by norm_num) m₃ hK₃
  obtain ⟨N₄,h₄⟩ := RepulsiveChaos.polylog_le_rpow 0.003517 (2*K₄) (by norm_num) m₄ (by positivity)
  refine ⟨max 2 (max (max N₁ N₂) (max N₃ N₄)),?_⟩
  intro N hN P a₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀ β hcase hβ
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ logScale N := by
    have hx₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact Real.log_nonneg (by linarith)
  obtain ⟨hm,hv,hc,hw⟩ := marker_raw_rates (show 1 ≤ N by omega) hcase hβ
  dsimp only
  have hL (K : ℝ) (j : ℕ) (h : 0 ≤ K) : 0 ≤ K*logScale N^j := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hm (hL _ _ hK₁)).trans ?_
    calc
      _ = (6*K₁*logScale N^m₁)*(N:ℝ)^(-0.163379:ℝ) := by ring
      _ ≤ (N:ℝ)^(0.013379:ℝ)*(N:ℝ)^(-0.163379:ℝ) :=
        mul_le_mul_of_nonneg_right (h₁ N (by omega)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num
  · rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hv (hL _ _ hK₂)).trans ?_
    calc
      _ = (2*K₂*logScale N^m₂)*(N:ℝ)^(-0.100374:ℝ) := by ring
      _ ≤ (N:ℝ)^(0.000004:ℝ)*(N:ℝ)^(-0.100374:ℝ) :=
        mul_le_mul_of_nonneg_right (h₂ N (by omega)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num
  · rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hc (hL _ _ hK₃)).trans ?_
    calc
      _ ≤ (N:ℝ)^(0.000015:ℝ)*(N:ℝ)^(-0.100435:ℝ) :=
        mul_le_mul_of_nonneg_right (h₃ N (by omega)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num
  · rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hw (hL _ _ hK₄)).trans ?_
    calc
      _ = (2*K₄*logScale N^m₄)*(N:ℝ)^(-0.203517:ℝ) := by ring
      _ ≤ (N:ℝ)^(0.003517:ℝ)*(N:ℝ)^(-0.203517:ℝ) :=
        mul_le_mul_of_nonneg_right (h₄ N (by omega)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num

end ChaosF.S7
