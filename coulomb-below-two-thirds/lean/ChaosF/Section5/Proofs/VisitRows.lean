module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.MidDefs
public import ChaosF.Section5.Proofs.VisitGramCompare
public import ChaosF.Section5.Proofs.PieceDerivativeParameters

@[expose] public section
namespace ChaosF.S5
open MeasureTheory Set Classical
open scoped ENNReal
set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
theorem visit_rows_proof (Bs : ℕ → ℝ) (T pad Cf cf a A : ℝ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ w ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        (∀ i, ∑ j ∈ Dᶜ.erase i, Q.I E N A t (w i) (w j) ≤ C * logScale N ^ m * (1 + Q.m N)) ∧
        (∀ i ∈ Dᶜ, ∑ j ∈ Dᶜ, N * ∫ z, ‖Q.G E N t (w i) z‖ * ‖Q.G E N t (w j) z‖ ∂(markLaw E.f t) ≤ C * logScale N ^ m * (charge N / scRho N ^ 2 * scTau N ^ 3 + scTau N ^ 4)) ∧
        ∀ i ∈ Dᶜ, ∑ j ∈ Dᶜ, N * ∫ z, Q.I E N A t (w i) z * Q.I E N A t (w j) z ∂(markLaw E.f t) ≤ C * logScale N ^ m * (Q.m N + Q.m N ^ 2) := by
  let B := max A 12
  have hB : 1≤B := hA.trans (le_max_left _ _)
  obtain ⟨C,hC,Nw,hw⟩ := Proofs.visit_weight_parameters T pad Cf cf B hB
  obtain ⟨Cd,hCd,Nd,hd⟩ := Proofs.piece_derivative_parameters Bs T pad Cf cf
  obtain ⟨Co,hCo,k,No,ho⟩ := Proofs.visit_gram_omit (α:=Phase) a C ha hC
  by_cases hp : 0<pad
  · obtain ⟨Np,hNp⟩ := Proofs.visit_tau_small (pad/2) (by positivity)
    let C' := Co+4*Cd^2*Co
    have hC' : 0<C' := by positivity
    refine ⟨C',hC',k,max Nw (max Nd (max No Np)),?_⟩
    intro E hE hT N hN h2 Q hQ t ht
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
    have hr : 0<Q.r := (Real.rpow_pos_of_pos hn (-5:ℝ)).trans_le hQ.low
    obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := Proofs.visit_lag_params N h2 Q.v₀ Q.v hQ.lag
    have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
    have hm : 0<Q.m N := by unfold Piece.m; positivity
    have hM : Q.m N/N=scTau N*Q.r^2 := by unfold Piece.m; field_simp
    have ht' : t∈Icc 0 E.T := by rwa [hT]
    have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    let μ := markLaw E.f t
    letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
    let W := Q.I E N B t
    have ⟨hWm,hWdata⟩ := hw E hE hT N (by omega) h2 t ht Q.r Q.v₀ Q.v hr hQ.high hv₀ hv₀v hv hvτ
    have hWm' : Measurable (Function.uncurry W) := by
      change Measurable (Function.uncurry (fun x y => Q.I E N B t x y))
      simpa only [Piece.I,Piece.ell,hM] using hWm
    have hWb (x y : Phase) : 0≤W x y ∧ W x y≤C := by
      simpa only [W,Piece.I,Piece.ell,hM] using (hWdata x).1 y
    have hWr (x : Phase) : ∫ y,W x y ∂μ≤C*Q.m N/N := by
      rw [mul_div_assoc,hM]
      simpa only [μ,W,Piece.I,Piece.ell,hM] using (hWdata x).2
    have hWs (x y : Phase) : W x y=W y x := by
      unfold W Piece.I
      congr 2
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp only
      rw [norm_sub_rev ((E.φ (t+u) t x).1),norm_sub_rev ((E.φ (t+u) t x).2)]
    have hcomp (D : ℝ) (hD : D≤B) (x y : Phase) : 0≤Q.I E N D t x y ∧ Q.I E N D t x y≤W x y := by
      simpa only [W,Piece.I,Piece.ell,hM] using
        Proofs.visit_weight_radius hE ht' hτ.le (hNp N (by omega)) hr hv₀ hv₀v hv hvτ D B hD x y
    have hKodd (x : Pos) : Q.K (-x) = -Q.K x := by
      obtain ⟨g,hg⟩ := hQ.shell.radial
      rw [hg (-x),hg x,norm_neg,smul_neg]
    let b := Cd*(Q.U N/Q.ell)
    have hb : 0≤b := by unfold b Piece.U Piece.ar charge; positivity
    have hgrad (x y : Phase) : 0≤‖Q.G E N t x y‖ ∧ ‖Q.G E N t x y‖≤b*W x y := by
      refine ⟨norm_nonneg _,?_⟩
      have hh := (hd E hE hT N (by omega) h2 t ht Q.r Q.v₀ Q.v hr hQ.lag
        Q.K (hQ.shell.smooth.of_le (by simp)) hKodd (fun j _ z=>hQ.shell.bounds j z) hQ.shell.support x y).2 1 (by norm_num) 0 (by simp [div_nonneg hr.le hv.le])
      have hd' : ‖fderiv ℝ (Q.F E N t x y) 0‖≤b*Q.I E N 12 t x y := by
        rw [norm_iteratedFDeriv_one] at hh
        change ‖fderiv ℝ (fun s => Q.F E N t x y s) 0‖≤_
        simpa only [b,Piece.F,Piece.P,bracket,Piece.U,Piece.ar,Piece.ell,Piece.I,hM,ChaosF.S3.ref,pow_one,div_eq_mul_inv,mul_assoc] using hh
      have hcmp := (hcomp 12 (le_max_right _ _) x y).2
      unfold Piece.G
      calc
        _ ≤ ‖fderiv ℝ (Q.F E N t x y) 0‖*‖ContinuousLinearMap.inl ℝ Phase Phase‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (Q.F E N t x y) 0‖ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one (𝕜:=ℝ) (E:=Phase) (F:=Phase)) (norm_nonneg _)
        _ ≤ b*Q.I E N 12 t x y := hd'
        _ ≤ b*W x y := mul_le_mul_of_nonneg_left hcmp hb
    obtain ⟨G,hGm,hGp,hG⟩ := ho N (by omega) h2 μ W (Q.m N) hm hWm' hWs hWb hWr
    refine ⟨G,⟨hGm,?_⟩,?_⟩
    · simpa only [RepulsiveChaos.productLaw,CoulombCutoff.productLaw,RepulsiveChaos.markLaw,CoulombCutoff.initialMeasure,μ,one_mul] using hGp
    · intro w hw
      obtain ⟨D,hD,hrow,hgram⟩ := hG w hw
      have hCA : Co≤C' := by unfold C'; exact le_add_of_nonneg_right (by positivity)
      have hlog : 0≤logScale N^k := pow_nonneg (zero_le_one.trans (Proofs.mid_logScale_one_le N h2)) _
      have hpN : 0≤likelihoodScale N := Real.rpow_nonneg hn.le _
      have hc (s : ℝ) (hs : 0≤s) : Co*logScale N^k*s≤C'*logScale N^k*s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hlog) hs
      refine ⟨D,hD.trans (hc _ hpN),?_,?_,?_⟩
      · intro i
        exact (Finset.sum_le_sum fun j _=>(hcomp A (le_max_left _ _) (w i) (w j)).2).trans
          ((hrow i).trans (hc _ (by positivity)))
      · intro i hi
        have hcmp (j : Fin N) := Proofs.visit_gram_compare μ N W C hC.le hWm' hWb
          (fun x y=>‖Q.G E N t x y‖) b hb hgrad (w i) (w j)
        calc
          _ ≤ ∑ j∈Dᶜ,b^2*Proofs.visitGram μ N W (w i) (w j) := Finset.sum_le_sum fun j _=>hcmp j
          _ = b^2*∑ j∈Dᶜ,Proofs.visitGram μ N W (w i) (w j) := (Finset.mul_sum ..).symm
          _ ≤ b^2*(Co*logScale N^k*(Q.m N+Q.m N^2)) := mul_le_mul_of_nonneg_left (hgram i hi) (sq_nonneg b)
          _ = Cd^2*Co*logScale N^k*((Q.U N/Q.ell)^2*(Q.m N+Q.m N^2)) := by unfold b; ring
          _ ≤ Cd^2*Co*logScale N^k*(4*(charge N/scRho N^2*scTau N^3+scTau N^4)) :=
            mul_le_mul_of_nonneg_left (Proofs.visit_gram_scale N h2 Q.r Q.v hr hQ.high hv hvτ) (by positivity)
          _ ≤ _ := by
            have hcc : 4*Cd^2*Co≤C' := by unfold C'; linarith
            calc
              _ = (4*Cd^2*Co)*logScale N^k*(charge N/scRho N^2*scTau N^3+scTau N^4) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hlog) (by unfold charge scTau scRho powScale; positivity)
      · intro i hi
        have hcmp (j : Fin N) := Proofs.visit_gram_compare μ N W C hC.le hWm' hWb
          (Q.I E N A t) 1 zero_le_one (fun x y=>by simpa only [one_mul] using hcomp A (le_max_left _ _) x y) (w i) (w j)
        exact (Finset.sum_le_sum fun j _=>by simpa only [one_pow,one_mul] using hcmp j).trans
          ((hgram i hi).trans (hc _ (by positivity)))
  · exact ⟨1,one_pos,0,0,fun E hE=>False.elim (hp hE.data.pad_pos)⟩

end ChaosF.S5
