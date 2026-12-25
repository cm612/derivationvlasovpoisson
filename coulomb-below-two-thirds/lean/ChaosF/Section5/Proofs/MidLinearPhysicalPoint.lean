module
public import ChaosF.Section5.Proofs.MidLinearCommonList
public import ChaosF.Section5.Proofs.MidLinearCrude
public import ChaosF.Section5.Proofs.MidLinearFinalScale
public import ChaosF.Section5.Proofs.MidColourMargin

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

theorem mid_linear_guard_scale (K l : ℝ) (hK : 1≤K) (hl : 1≤l) :
    5*K*(1+200*l)≤500000*K*l^2 ∧
    2*(5*K)*(1+(200*l)^2)≤500000*K*l^2 ∧ K≤500000*K*l^2 := by
  have hl2 : l≤l^2 := by nlinarith only [mul_nonneg (show 0≤l-1 by linarith) (show 0≤l by linarith)]
  have h1 : 1≤l^2 := hl.trans hl2
  have hp := mul_le_mul_of_nonneg_left h1 (show 0≤K by linarith)
  have hq := mul_le_mul_of_nonneg_left hl2 (show 0≤K by linarith)
  constructor
  · nlinarith only [hp,hq,mul_nonneg (show 0≤K by linarith) (sq_nonneg l)]
  constructor
  · nlinarith only [hp,mul_nonneg (show 0≤K by linarith) (sq_nonneg l)]
  · nlinarith only [hp,mul_nonneg (show 0≤K by linarith) (sq_nonneg l)]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem mid_linear_physical_point {N : ℕ} (hN : 2≤N) (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (g : Phase→Phase×ℝ) (w : Config N) (Q : Piece) (μ : Measure Phase)
    (A A' K Cg Cw d₀ d : ℝ) (hK : 1≤K) (hCg : 0≤Cg) (hCw : 0≤Cw)
    (hU : 0≤Q.U N) (hell : 0<Q.ell) (hm : 0≤Q.m N) (hh : 0≤scH N)
    (hγ : 0≤charge N/scRho N^2*scTau N^3+scTau N^4)
    (hb : 0≤min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N))
    (hO : 0≤scH N*scTau N^3*Q.r/Q.ar N^2)
    (hW : ∀ x y,0≤Q.I E N A I.b x y ∧ Q.I E N A I.b x y≤Q.I E N A' I.b x y)
    (hWb : ∀ x y,0≤Q.I E N A' I.b x y ∧ Q.I E N A' I.b x y≤Cw)
    (hG : ∀ x y,‖Q.G E N I.b x y‖≤Cg*(Q.U N/Q.ell)*Q.I E N A' I.b x y)
    (hC : ∀ x y,‖g (centralImpulse I E back M x y)‖≤4)
    (hUell : Q.U N/Q.ell≤2*(N:ℝ))
    (hfrac : 7*(N:ℝ)*(2*Real.exp (2-200*logScale N))≤(N:ℝ)^(-100:ℤ))
    (S : Finset (Fin N))
    (hrow : ∀ i∈S,∑ j∈S.erase i,Q.I E N A' I.b (w i) (w j)≤K*(1+Q.m N))
    (hgram : ∀ i∈S,∑ j∈S,visitGram μ N (fun x y=>‖Q.G E N I.b x y‖) (w i) (w j)≤K*(charge N/scRho N^2*scTau N^3+scTau N^4))
    (hfull : ∀ i∈S,‖∑ j∈univ.erase i,g (centralImpulse I E back M (w i) (w j))‖≤5*K*min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N))
    (hfullSq : ∑ i∈S,‖∑ j∈univ.erase i,g (centralImpulse I E back M (w i) (w j))‖^2≤5*K*scH N)
    (hrowSq : ∀ i∈S,∑ j,‖midClipArray (fun x y=>g (centralImpulse I E back M x y)) w i j‖^2≤5*K*(min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N))^2)
    (hTotSq : ∑ i∈S,∑ j,‖midClipArray (fun x y=>g (centralImpulse I E back M x y)) w i j‖^2≤5*K*scH N)
    (hdiag : centralOffSum S (fun i j=>Q.U N/Q.ell*Q.I E N A' I.b (w i) (w j)*‖g (centralImpulse I E back M (w i) (w j))‖)≤(N:ℝ)^(-d₀)*(likelihoodScale N*scH N))
    (hdiag' : centralOffSum S (fun i j=>Q.U N/Q.ell*Q.I E N A I.b (w i) (w j)*min Q.ell ‖coefA I E back M w i j‖)≤(N:ℝ)^(-d₀)*(likelihoodScale N*scH N))
    (hAbs : let L := (likelihoodScale N*scH N)*(N:ℝ)^(-1000*eta)
      let ε := (N:ℝ)^(-100:ℤ)
      let T := 40*(1+Cg)*(1+Cw)*(N:ℝ)^4
      let δ := (N:ℝ)^(-d₀)*(likelihoodScale N*scH N)
      8*(L+2*ε*T)+Cg*δ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) ∧
      8*L+16*ε*T+2*δ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) ∧
      δ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N))
    (hbad : let K' := 500000*K*logScale N^2
      let b := min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N)
      let L := (likelihoodScale N*scH N)*(N:ℝ)^(-1000*eta)
      let MP := 64*Cw*K'*(scH N*scTau N^3*Q.r/Q.ar N^2)
      ((univ.filter (fun c : Fin N→Bool=>w∈MidLinearBad μ (Q.I E N A' I.b) (Q.G E N I.b)
        (fun x y=>g (centralImpulse I E back M x y)) (Q.U N) Q.ell S c
        (K'*(1+Q.m N)) (K'*(charge N/scRho N^2*scTau N^3+scTau N^4)) (K'*b) (K'*scH N) L MP L)).card:ℝ)≤(N:ℝ)^(-100:ℤ)*2^N) :
    |∑ i∈S,∑ j∈S.erase i,Q.G E N I.b (w i) (w j) (coefC g (coefA I E back M w) i).1|≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) ∧
    centralOffSum S (fun i j=>Q.U N*Q.I E N A I.b (w i) (w j)*F0 (‖coefC g (coefA I E back M w) i‖/Q.ell))≤
      1024*Cw*(500000*K*logScale N^2)*(scH N*scTau N^3*Q.r/Q.ar N^2)+(N:ℝ)^(-d)*(likelihoodScale N*scH N) ∧
    centralOffSum S (fun i j=>Q.U N/Q.ell*Q.I E N A I.b (w i) (w j)*min Q.ell ‖coefA I E back M w i j‖)≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
  let K' := 500000*K*logScale N^2
  let b := min (Q.ell+tStar N+eStar N) (Real.sqrt (scH N/likelihoodScale N)+tStar N+eStar N)
  let L := (likelihoodScale N*scH N)*(N:ℝ)^(-1000*eta)
  let MP := 64*Cw*K'*(scH N*scTau N^3*Q.r/Q.ar N^2)
  let ε := (N:ℝ)^(-100:ℤ)
  let T := 40*(1+Cg)*(1+Cw)*(N:ℝ)^4
  let δ := (N:ℝ)^(-d₀)*(likelihoodScale N*scH N)
  have hlog := mid_logScale_one_le N hN
  obtain ⟨hB,hD₂,hKK⟩ := mid_linear_guard_scale K (logScale N) hK hlog
  have hK' : 0≤K' := (zero_le_one.trans hK).trans hKK
  have hL : 0≤L := by unfold L likelihoodScale; positivity
  have hMP : 0≤MP := by unfold MP; positivity
  obtain ⟨hlin,hpos⟩ := mid_linear_point hN μ (Q.I E N A' I.b) (Q.G E N I.b) (fun x y=>g (centralImpulse I E back M x y))
    (Q.U N) Q.ell Cg (K'*(1+Q.m N)) (K'*(charge N/scRho N^2*scTau N^3+scTau N^4)) (K'*b) (K'*scH N) L MP L (5*K) b (scH N) (200*logScale N) ε δ T
    hU hell hCg hL (by positivity) (by linarith) hb hh (by positivity) (by positivity) (by unfold T; positivity)
    (fun x y=>(hWb x y).1) hG (mul_le_mul_of_nonneg_right hB hb) (mul_le_mul_of_nonneg_right hD₂ hh) S w
    (fun i hi=>(hrow i hi).trans (mul_le_mul_of_nonneg_right hKK (by positivity)))
    (fun i hi=>(hgram i hi).trans (mul_le_mul_of_nonneg_right hKK hγ)) hfull hfullSq hrowSq hTotSq hdiag hfrac hbad
    (fun c=>mid_linear_crude hN _ _ _ _ _ Cw Cg hU hell hCw hCg hUell hWb hG hC S c w)
  simp_rw [mid_actual_clip_row] at hlin hpos
  refine ⟨hlin.trans hAbs.1,?_,hdiag'.trans hAbs.2.2⟩
  calc
    _ ≤ centralOffSum S (fun i j=>Q.U N*Q.I E N A' I.b (w i) (w j)*F0 (‖coefC g (coefA I E back M w) i‖/Q.ell)) := by
      unfold centralOffSum
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      dsimp only
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW _ _).2 hU)
        (mul_nonneg (div_nonneg (norm_nonneg _) hell.le) (le_min (div_nonneg (norm_nonneg _) hell.le) zero_le_one))
    _ ≤ _ := hpos.trans (by
      have ha := hAbs.2.1
      change 8*L+16*ε*T+2*δ≤_ at ha
      change 8*(2*MP+L+2*ε*T)+2*δ≤_
      unfold MP
      linarith only [ha])

end ChaosF.Proofs
