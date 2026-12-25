module
public import ChaosF.Section7.Proofs.CurShiftAggregate

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
/-- Simultaneous shell trimming and summation on a fixed sample and
an arbitrary retained list. Every subsequent force sum still uses
all third labels other than the two work endpoints. -/
theorem cur_shift_sample {F : Pred} {N n : ℕ} (hN : 3≤N) (L : Restart N) (P : Prof)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hI : L.InnerL)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Lip : ℝ≥0) (hLip : LipschitzWith Lip χ)
    (hP : F.P.Ok) (hε : 0<F.E.ε N) (hr : 0<rCur L) (hεr : F.E.ε N≤rCur L/16)
    (hRr : 32*scRf N≤rCur L) (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hερ : F.E.ε N≤scRho N) (hρR : 2*scRho N≤scRf N) (hspace : 3*scRf N≤scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/4) (hsv : 2*Cf*scTau N≤scBf N/8)
    (hrd : rCur L<dPlus L.I.h N)
    (A : ℝ) (hA : 0≤A)
    (hk : ∀ x y : Pos,y≠0→‖y‖≤‖x‖→‖fineK F.E F.Kt N x-fineK F.E F.Kt N y‖≤
      A*‖x-y‖*pth_work_profile (F.E.ε N) ‖y‖*((max (F.E.ε N) ‖y‖)^3)⁻¹)
    (B : ℝ) (hh : 0<L.I.h) (hB : 2*B≤scRf N) (hBv : 2*B≤L.I.h*scBf N/8)
    (p : Config N×(Fin N→Pos)) (hξ : ∀ k,‖p.2 k‖≤1)
    (S S₀ : Finset (Fin N)) (hS : S⊆S₀) (hS₀ : L.I.Prices F.E false Λ S₀ (shift p.1 p.2))
    (hsep : ∀ i∈S,∀ k,k∉S₀→∀ u∈Icc L.I.a L.I.b,dPlus L.I.h N≤‖(F.rel L.I.a (shift p.1 p.2) i k u).1‖)
    (hdens : ∀ i∈S,∀ j∈S,0<F.mult L.I.a (shift p.1 p.2) i j→
      F.den L.I.a (shift p.1 p.2) i j=1 ∧ F.den L.I.a (shift p.1 p.2) j i=1)
    (hdisp : ∀ i∈S,∀ j,∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ p.1 i j t‖+L.I.h*‖deriv (Tcur F L χ p.1 i j) t‖≤B)
    (H : ℝ) (hH : 1≤H) (hΛ : max 0 Λ≤H) (hn : (n:ℝ)≤H*likelihoodScale N)
    (hQ : 1≤charge N/rCur L^3)
    (hC : ∀ i j,0≤L.I.Bker F.E false (rCur L) (p.1 i) (p.1 j))
    (hCrows : ∀ i∈S,∑ k∈Finset.univ.erase i,L.I.Bker F.E false (rCur L) (p.1 i) (p.1 k)≤H*(charge N/rCur L^3))
    (hCcols : ∀ k,∑ i∈S.erase k,L.I.Bker F.E false (rCur L) (p.1 i) (p.1 k)≤H*(charge N/rCur L^3))
    (hMrows : ∀ i,((Finset.univ.filter (fun j=>0<curRow N S (curBadSource (F:=F) L.I.a (shift p.1 p.2)) i j)).card:ℝ)≤1000*H)
    (hMcols : ∀ j,((Finset.univ.filter (fun i=>0<curRow N S (curBadSource (F:=F) L.I.a (shift p.1 p.2)) i j)).card:ℝ)≤1000*H)
    (hU : ∀ i∈S,‖(p.1 i).2‖≤logScale N^2)
    (D Dh : ℝ)
    (hm : ∀ r∈shells F.E N,∀ k,0≤curShiftMass L Bs Cf cf D Dh (logScale N^2) r k)
    (hm' : ∀ r∈shells F.E N,∀ k,curShiftMass L Bs Cf cf D Dh (logScale N^2) r k≤H*curShiftBudgetBase L k)
    (hG : ∀ r∈shells F.E N,∀ f : Bool,∀ k,CurStarEvent (n:=n)
      (fun t=>curShiftTriple F L χ B r (logScale N^2) Cf f (curShiftKernel F L χ r k) t p)
      (curShiftMass L Bs Cf cf D Dh (logScale N^2) r k)) :
    let Cstar := 40000*(1+896*A*Cf*(1+2*Cf+256*(64+4*(Lip:ℝ)))+448*(2+max 0 (Bs 0))*Cf)
    ∃ O : Finset (Fin N),(O.card:ℝ)≤3840000*logScale N*H^3*likelihoodScale N ∧
      ∑ i∈S\O,∑ j∈(S\O).erase i,
        |F.mult L.I.a (shift p.1 p.2) i j*F.work L.I.a (shift p.1 p.2) (Icc L.I.a L.I.b) i j-
        F.workAt L.I.a (shift p.1 p.2) (ycur F L χ p.1 (shift p.1 p.2) i j) (Icc L.I.a L.I.b) i j|≤
        Cstar*16*logScale N*H^3*
          (L.I.h^2*scRf N*(curShiftBudgetBase L 0+curShiftBudgetBase L 1+2*likelihoodScale N*scM F.E.β N*(charge N/rCur L^3))+
            L.I.h*curShiftBudgetBase L 2+curShiftBudgetBase L 3) := by
  classical
  intro Cstar
  let Z := shift p.1 p.2
  let C := fun i j=>L.I.Bker F.E false (rCur L) (p.1 i) (p.1 j)
  let Np := curNearImp F L χ Z
  let Mp := curBadSource (F:=F) L.I.a Z
  let ι := {r : ℝ // r∈shells F.E N}×Bool
  let W := fun d : ι=>curFinePrice F L χ B d.1.1 d.2 p
  let V := fun (d : ι) i j=>if curShiftFine F L χ B d.1.1 d.2 p i j then charge N/d.1.1 else 0
  let b := curShiftBudgetBase L
  let P₀ := likelihoodScale N
  let M := scM F.E.β N
  let Q := charge N/rCur L^3
  have hCf := hF.env.data.C_pos.le
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp0 : 1≤P₀ := Real.one_le_rpow hn1 (by norm_num [likelihoodScale,eta])
  have hlog := st_logScale_one hF.two
  have hR0 : 0<scRf N := Real.rpow_pos_of_pos hn0 _
  have hq : 0<charge N := by unfold charge; positivity
  have hM : 0≤M := by unfold M scM; positivity
  have hQ0 : 0≤Q := by positivity
  have hb (k : Fin 4) : 0<b k := by
    have hτ : 0<scTau N := Real.rpow_pos_of_pos hn0 _
    have hρ : 0<scRho N := Real.rpow_pos_of_pos hn0 _
    have hGG : 0<GG N := by unfold GG gg gz charge; positivity
    have hff : 0<ff N := by unfold ff; positivity
    fin_cases k <;> norm_num [b,curShiftBudgetBase] <;> positivity
  have hNp (i j : Fin N) : 0≤Np i j := mul_nonneg hq.le (integral_nonneg fun _=>norm_nonneg _)
  have hMp : ∀ i j,0≤Mp i j := cur_bad_source_nonneg L.I.a Z
  have hnearRows := cur_near_source_rows L P Bs T pad Cf cf Λ hF χ hχ hε hr hεr
    (by linarith : scRf N≤rCur L/16) hrd Z S₀ S hS hS₀ hsep
  have hRd : 3*scRf N≤dPlus L.I.h N := by linarith
  have hεd : F.E.ε N≤dPlus L.I.h N := by linarith
  have hcardι : (Fintype.card ι:ℝ)≤16*logScale N := by
    unfold ι
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    push_cast
    linarith [pth_compare_card F hF.two hF.env.beta]
  have hShell (d : ι) : ∃ O : Finset (Fin N),(O.card:ℝ)≤240000*H^3*P₀ ∧
      ∀ O',O⊆O'→curPriceSum (S\O') (W d)≤60*H^3*(b 0+P₀*M*Q) ∧
      curStarSum (S\O') (W d) C≤60*H^3*(b 1+P₀*M*Q) ∧
      curStarSum (S\O') (W d) Np≤20000*H^3*b 2 ∧ curStarSum (S\O') (V d) Mp≤20000*H^3*b 3 := by
    let r := d.1.1
    have hrange := pth_work_shell_range F hF.two hF.env.beta r d.1.2
    have hr' := hε.trans_le hrange.1
    have hprice : charge N/r^2≤M := by unfold M scM; exact div_le_div_of_nonneg_left hq.le (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hrange.1 2)
    exact cur_shift_shell_all hN L χ B r (logScale N^2) Cf hr' d.2 p S S₀ hS Λ hS₀
      (fun i j=>cur_shift_fine_near L P Bs T pad Cf cf Λ hF hL χ B r hB hh hrange.2 hρR hRd hεd p i j d.2)
      (fun i hi j hj=>cur_shift_fine_coarse L P Bs T pad Cf cf Λ hF hL χ B r (logScale N^2) hB hh (by positivity) hrange.2 hρR hexp p hξ i j (hU i hi) (hU j hj) d.2)
      H M Q P₀ hH hp0 hQ hΛ hn hprice C Np Mp hC hNp hMp hCrows hCcols
      (fun i=>(hnearRows.1 i).trans (by linarith)) (fun j=>(hnearRows.2 j).trans (by linarith))
      hMrows hMcols (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
      (fun k=>curShiftMass L Bs Cf cf D Dh (logScale N^2) r k) b (hm r d.1.2) hb (hm' r d.1.2) (hG r d.1.2 d.2)
  choose O hO hcost using hShell
  let O' := Finset.univ.biUnion O
  have hO' : (O'.card:ℝ)≤3840000*logScale N*H^3*P₀ := by
    calc
      (O'.card:ℝ) ≤ ∑ d : ι,((O d).card:ℝ) := by rw [←Nat.cast_sum]; exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _d : ι,240000*H^3*P₀ := Finset.sum_le_sum fun d _=>hO d
      _ = (Fintype.card ι:ℝ)*(240000*H^3*P₀) := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcardι (by positivity)).trans_eq (by ring)
  refine ⟨O',hO',?_⟩
  let S' := S\O'
  have hOsub (d : ι) : O d⊆O' := by intro i hi; exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,hi⟩
  have hWs (d : ι) (i j : Fin N) : W d i j=W d j i := by unfold W curFinePrice; rw [cur_shift_fine_symm L χ B d.1.1 d.2 p i j]
  have hVs (d : ι) (i j : Fin N) : V d i j=V d j i := by unfold V; rw [cur_shift_fine_symm L χ B d.1.1 d.2 p i j]
  have hWsum (i j : Fin N) : (∑ d : ι,W d i j)=∑ r∈shells F.E N,∑ f : Bool,curFinePrice F L χ B r f p i j := by
    rw [Fintype.sum_prod_type]
    change (∑ x∈(shells F.E N).attach,∑ f : Bool,curFinePrice F L χ B x.1 f p i j)=_
    exact Finset.sum_attach (shells F.E N) (fun r : ℝ=>∑ f : Bool,curFinePrice F L χ B r f p i j)
  have hVsum (i j : Fin N) : (∑ r∈shells F.E N,curFineWorkPrice F L χ B r p i j)≤∑ d : ι,V d i j := by
    rw [Fintype.sum_prod_type,←Finset.sum_attach]
    apply Finset.sum_le_sum
    intro r _
    rw [Fintype.sum_bool]
    exact le_add_of_nonneg_right (by unfold V; split_ifs <;> first | exact div_nonneg hq.le (hε.trans_le (pth_work_shell_range F hF.two hF.env.beta r.1 r.2).1).le | exact le_rfl)
  let K := 256*(64+4*(Lip:ℝ))
  let u := 448*A*Cf
  let v := 224*(2+max 0 (Bs 0))*Cf
  let a₀ := L.I.h^2*scRf N*(2*Cf)
  let a₁ := L.I.h^2*scRf N*K
  let a₂ := L.I.h
  let err := fun i j=>|F.mult L.I.a Z i j*F.work L.I.a Z (Icc L.I.a L.I.b) i j-
        F.workAt L.I.a Z (ycur F L χ p.1 Z i j) (Icc L.I.a L.I.b) i j|
  have hpair (i : Fin N) (hi : i∈S') (j : Fin N) (hj : j∈S'.erase i) :=
    cur_shift_pair_combined L P Bs T pad Cf cf Λ hF hL hI χ hχ Lip hLip hP hε hr hεr hRr hexp hερ
      (by linarith : scRho N≤scRf N) hspace hs hsv A hA hk B hh hB hBv p hξ i j
      (hdens i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).1)
      (hdisp i (Finset.mem_sdiff.mp hi).1 j) (hdisp j (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).1 i)
  have hmult0 (i j : Fin N) : 0≤curMultCount F L.I.a Z i j := Finset.sum_nonneg fun _ _=>cur_bad_source_nonneg _ _ _ _
  have hAggPair : ∀ i∈S',∀ j∈S'.erase i,
      err i j≤u*((a₀+a₁*(∑ k∈(Finset.univ.erase i).erase j,C i k)+a₂*(∑ k∈(Finset.univ.erase i).erase j,Np i k))+
        (a₀+a₁*(∑ k∈(Finset.univ.erase j).erase i,C j k)+a₂*(∑ k∈(Finset.univ.erase j).erase i,Np j k)))*(∑ d : ι,W d i j)+
        v*(∑ d : ι,V d i j)*((∑ k∈(Finset.univ.erase i).erase j,Mp i k)+(∑ k∈(Finset.univ.erase j).erase i,Mp j k)) := by
    intro i hi j hj
    have H := hpair i hi j hj
    dsimp only at H
    rw [←hWsum] at H
    have Hv := mul_le_mul_of_nonneg_right (hVsum i j) (add_nonneg (hmult0 i j) (hmult0 j i))
    have Hv' := mul_le_mul_of_nonneg_left Hv (show 0≤v by positivity)
    calc
      _ ≤ u*(curShiftD F L χ Lip Cf p.1 Z i j+curShiftD F L χ Lip Cf p.1 Z j i)*(∑ d : ι,W d i j)+
          v*((∑ r∈shells F.E N,curFineWorkPrice F L χ B r p i j)*(curMultCount F L.I.a Z i j+curMultCount F L.I.a Z j i)) := by
        refine H.trans_eq ?_
        unfold Z u v
        ring
      _ ≤ u*(curShiftD F L χ Lip Cf p.1 Z i j+curShiftD F L χ Lip Cf p.1 Z j i)*(∑ d : ι,W d i j)+
          v*((∑ d : ι,V d i j)*(curMultCount F L.I.a Z i j+curMultCount F L.I.a Z j i)) :=
        add_le_add le_rfl Hv'
      _ = _ := by unfold curShiftD curMultCount a₀ a₁ a₂ K u v C Np Mp curBadSource; ring
  have H' := cur_aggregate_pair_cost S' W V C Np Mp hWs hVs a₀ a₁ a₂ u v err hAggPair
  refine H'.trans ?_
  have hsum : ∀ d : ι,curPriceSum S' (W d)≤60*H^3*(b 0+P₀*M*Q) ∧
      curStarSum S' (W d) C≤60*H^3*(b 1+P₀*M*Q) ∧ curStarSum S' (W d) Np≤20000*H^3*b 2 ∧ curStarSum S' (V d) Mp≤20000*H^3*b 3 :=
    fun d=>hcost d O' (hOsub d)
  have hnH : 0≤H := by linarith
  have h₀ : 0≤a₀ := by unfold a₀; positivity
  have h₁ : 0≤a₁ := by unfold a₁ K; positivity
  have h₂ : 0≤a₂ := hh.le
  have h3 : 0≤u := by unfold u; positivity
  have h4 : 0≤v := by unfold v; positivity
  calc
    _ ≤ 2*u*(∑ _d : ι,(a₀*(60*H^3*(b 0+P₀*M*Q))+a₁*(60*H^3*(b 1+P₀*M*Q))+a₂*(20000*H^3*b 2)))+
      2*v*(∑ _d : ι,20000*H^3*b 3) := by gcongr; exact (hsum _).1; exact (hsum _).2.1; exact (hsum _).2.2.1; exact (hsum _).2.2.2
    _ ≤ Cstar*16*logScale N*H^3*(L.I.h^2*scRf N*(b 0+b 1+2*P₀*M*Q)+L.I.h*b 2+b 3) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hcard : 0≤(Fintype.card ι:ℝ) := Nat.cast_nonneg _
      unfold a₀ a₁ a₂
      have hK : 0≤K := by unfold K; positivity
      have hCstar : 0≤Cstar := by unfold Cstar; positivity
      have hB0 : 0≤b 0+P₀*M*Q := add_nonneg (hb 0).le (mul_nonneg (mul_nonneg (zero_le_one.trans hp0) hM) hQ0)
      have hB1 : 0≤b 1+P₀*M*Q := add_nonneg (hb 1).le (mul_nonneg (mul_nonneg (zero_le_one.trans hp0) hM) hQ0)
      have hB2 := (hb 2).le
      have hB3 := (hb 3).le
      -- The common constant is deliberately generous; isolate each
      -- positive term before the final algebraic combination.
      have heC : Cstar=40000*(1+2*u*(1+2*Cf+K)+2*v) := by unfold Cstar u v K; ring
      have hup : 0≤2*u*(1+2*Cf+K) := by positivity
      have hvp : 0≤2*v := by positivity
      have h00 : 2*u*(2*Cf)*60≤Cstar := by rw [heC]; nlinarith [mul_nonneg h3 hK,mul_nonneg h3 hCf]
      have h11 : 2*u*K*60≤Cstar := by rw [heC]; nlinarith [mul_nonneg h3 hK,mul_nonneg h3 hCf]
      have h22 : 2*u*20000≤Cstar := by rw [heC]; nlinarith [mul_nonneg h3 hK,mul_nonneg h3 hCf]
      have h33 : 2*v*20000≤Cstar := by rw [heC]; nlinarith [hup]
      have hR : 0≤L.I.h^2*scRf N := by positivity
      calc
        _ = (Fintype.card ι:ℝ)*H^3*((2*u*(2*Cf)*60)*(L.I.h^2*scRf N*(b 0+P₀*M*Q))+
          (2*u*K*60)*(L.I.h^2*scRf N*(b 1+P₀*M*Q))+(2*u*20000)*(L.I.h*b 2)+(2*v*20000)*b 3) := by ring
        _ ≤ (16*logScale N)*H^3*(Cstar*(L.I.h^2*scRf N*(b 0+P₀*M*Q))+
          Cstar*(L.I.h^2*scRf N*(b 1+P₀*M*Q))+Cstar*(L.I.h*b 2)+Cstar*b 3) := by gcongr
        _ = _ := by ring

end ChaosF.Proofs
