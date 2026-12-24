module
public import ChaosF.Section5.Proofs.FutureRootInputs
public import ChaosF.Section5.Proofs.FutureRootTime
public import ChaosF.Section5.Proofs.FutureOrientationCosts
public import ChaosF.Section5.Proofs.FutureRetained
public import ChaosF.Section5.Proofs.FutureWeightBound
public import ChaosF.Section4.Proofs.PointwiseErr

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Exact future visit error conclusion, with the definitionally
equal aStep and charge/d³ in place of the aliases in MidNodes. -/
def FutureVisitConclusion (χ : ℝ→ℝ) (Bs : ℕ→ℝ) (T pad Cf cf a A : ℝ)
    (r : RunConst) (Cl : ℝ) (ml m₁ : ℕ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → Q.m N ≤ 1 → Q.r ≤ scH N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧ ∀ back,
          ∑ i ∈ S₁, ∑ j ∈ S₁.erase i, Q.I E N A I.b (fin I E Z back i) (fin I E Z back j) * I.err E Z back i ≤
            C * logScale N ^ m * (scH N * (CPlus (E.ε N) (scH N) (scd N) N + S4.aStep N) * Q.m N + S4.aStep N * Q.r +
              scH N ^ 2 * (charge N/scd N^3) * (scd N / scH N) * Real.sqrt (N * Q.m N * scH N) + scH N * likelihoodScale N * (charge N / scd N ^ 2 + scH N))

set_option maxHeartbeats 750000 in
/-- Genuine endpoint visits, with explicit inputs for the two
statements still under development in Section 4. -/
theorem future_visit_error_positive (χ : ℝ→ℝ) (Bs : ℕ→ℝ) (T pad Cf cf a A : ℝ)
    (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) (ha : 0<a) (hA : 1≤A)
    (r : RunConst) (Cl : ℝ) (hCl : 0≤Cl) (ml m₁ : ℕ)
    (hPoint : FuturePointwiseInput χ T pad Cf cf (a+2) r Cl ml m₁)
    (hSum : FutureForceSumInput χ T pad Cf cf (a+2) r Cl ml m₁) :
    FutureVisitConclusion χ Bs T pad Cf cf a A r Cl ml m₁ := by
  classical
  obtain ⟨Cp,hCp,kp,lp,mtp,Np,hPoint⟩ := hPoint
  obtain ⟨Cu,hCu,ku,lu,mtu,Nu,hSum⟩ := hSum
  obtain ⟨C,D,hC,hD,k,mte,Ne,hTest⟩ := future_endpoint_tests T pad Cf cf A (a+1) Cl hp hT hcf hA (by linarith) hCl ml
  obtain ⟨Ng,hGeom⟩ := future_actual_geometry pad Cf Cl A hp hCl hA ml
  obtain ⟨Cw,hCw,Nw,hWeight⟩ := future_weight_support T pad Cf cf A hA Bs
  obtain ⟨Nr,hErr⟩ := err_le_fdiff_proof T pad Cf cf
  obtain ⟨Nl,hPart⟩ := partition_lengths_proof T hT
  let C' := 6*35^4*(2*Real.exp 1*C+32*(a+7)*D*Cl^2)
  let k' := 8+max 20 (k+2*ml)
  let B := 1+2*Cp+2*Cu+D*Cl+D+C'*A^2+C'
  let K₀ := kp+ku+k+ml+k'
  let Cfinal := 2*(B+3*Cw*B^2)+Cp+Cu+2*(lp:ℝ)*(D+C')+1
  have hC' : 0<C' := by unfold C'; positivity
  have hB : 0<B := by unfold B; positivity
  have hF : 0<Cfinal := by unfold Cfinal; positivity
  have hDC : 0≤D*Cl := mul_nonneg hD.le hCl
  have hCA : 0≤C'*A^2 := by positivity
  have hcP : 2*Cp≤B := by unfold B; linarith
  have hcU : 2*Cu≤B := by unfold B; linarith
  have hcM : D*Cl≤B := by unfold B; linarith
  have hcE : D≤B := by unfold B; linarith
  have hcI : C'*A^2≤B := by unfold B; linarith
  have hcoef : 0≤2*(B+3*Cw*B^2) := by positivity
  have hFlist : Cp+Cu+2*(lp:ℝ)*(D+C')≤Cfinal := by unfold Cfinal; linarith
  have hFscale : 2*(B+3*Cw*B^2)≤Cfinal := by
    unfold Cfinal
    have : 0≤2*(lp:ℝ)*(D+C') := by positivity
    linarith
  refine ⟨Cfinal,hF,2*K₀,lp,max (max mtp mtu+1) mte+1,max Np (max Nu (max Ne (max Ng (max Nw (max Nr Nl))))),?_⟩
  intro E hE hET N hN h2 Q hQ hm _
  have hQpos : 0<Q.r := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hQ.low
  have hm' : (N:ℝ)*scTau N*Q.r^2≤1 := hm
  obtain ⟨hAr,hτ,hpad,hsm,hsm₁,hsm₂,hΛh⟩ := hGeom N (by omega) h2 Q.r hQpos hm'
  obtain ⟨K,n,hK,hn,hCover,hEndpoint⟩ := hTest E hE hET N (by omega) h2
  have hn' : (n:ℝ)≤(a+7)*likelihoodScale N := by simpa only [show a+1+6=a+7 by ring] using hn
  have hlik : 1≤likelihoodScale N := by unfold likelihoodScale; exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hPt := hPoint E hE hET N (by omega) h2
  have hSu := hSum E hE hET N (by omega) h2
  have hPS := tested_and_proof h2 (show a+1+1≤a+2 by ring_nf; exact le_rfl) hPt hSu hlik
  have hAll := tested_and_proof h2 (show a+1≤a+1 by rfl) hPS (hEndpoint Q.r hQpos hm' hAr) hlik
  obtain ⟨F,G,hFcard,hG,hPass⟩ := hAll
  refine ⟨F,G,hFcard,hG,?_⟩
  intro te hte Z hZ hPass'
  obtain ⟨⟨hPt',hSu'⟩,_,hte',hEP⟩ := hPass te hte Z hZ hPass'
  intro R hR j hj I S₀ S hList
  obtain ⟨_,_,_,_,_,hL,_,_,_⟩ := hPart N (by omega)
  obtain ⟨hI,ht,hP,hPpos,hia,hib⟩ := future_run_inner h2 hET hT hte' hL R j hj
  change I.a=startOf (innerLen T N) j at hia
  change I.b=endOf (innerLen T N) te j at hib
  have ht' : I.InTime E.T := by rw [hET]; exact ht
  have hb : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have hEndpoint' (back : Bool) : FutureExteriorAt E T A Cl D ml k I.b Q.r (I.ref E Z back I.b) ∧
      FutureInternalAt E C K n I.b (A*Q.r) (I.ref E Z back I.b) := by
    have he := hEP j hj back
    have hw : I.ref E Z back I.b = (fun i=>E.φ (endOf (innerLen T N) te j)
      (if back then endOf (innerLen T N) te j else startOf (innerLen T N) j)
      (Z (if back then endOf (innerLen T N) te j else startOf (innerLen T N) j) i)) := by
      funext i; simp only [Step.ref,Env.bar,Step.from',hia,hib]
    rw [hw,hib]
    exact he
  obtain ⟨Sp,hSp,hSpList,hPC⟩ := hPt' R hR j hj S₀ S hList
  obtain ⟨Su,hSu,hSuList,hUC⟩ := hSu' R hR j hj S₀ S hList
  have hCost (back : Bool) := future_orientation_costs h2 hE hET hI ht hA (show 0<a+3 by linarith) hCl hC hD hQpos hAr hτ hpad hsm hsm₁ hsm₂
    ml k m₁ K n hΛh hK (by simpa only [show a+3+4=a+7 by ring] using hn') hCover χ Z S₀ S hList back
    (hEndpoint' back).1 (hEndpoint' back).2
  obtain ⟨sf,hsf,Of,hOf,hCf⟩ := hCost false
  obtain ⟨sb,hsb,Ob,hOb,hCb⟩ := hCost true
  let L := logScale N
  let Om := D*L^k+C'*L^k'
  have hlog : 1≤L := mid_logScale_one_le N h2
  have hOm : 0≤Om := by unfold Om; positivity [show 0≤L by linarith]
  have ho₁ : (Of.card:ℝ)≤Om*I.P := (show (Of.card:ℝ)≤D*L^k*likelihoodScale N+C'*L^k'*likelihoodScale N by simpa only [C',k',L,show a+3+4=a+7 by ring] using hOf).trans ((show D*L^k*likelihoodScale N+C'*L^k'*likelihoodScale N=Om*likelihoodScale N by unfold Om; ring).le.trans (mul_le_mul_of_nonneg_left hP hOm))
  have ho₂ : (Ob.card:ℝ)≤Om*I.P := (show (Ob.card:ℝ)≤D*L^k*likelihoodScale N+C'*L^k'*likelihoodScale N by simpa only [C',k',L,show a+3+4=a+7 by ring] using hOb).trans ((show D*L^k*likelihoodScale N+C'*L^k'*likelihoodScale N=Om*likelihoodScale N by unfold Om; ring).le.trans (mul_le_mul_of_nonneg_left hP hOm))
  obtain ⟨S',hS'p,hS'u,hS'f,hS'b,hS'List⟩ := future_retained I Z Sp Su Of Ob (Cp*L^kp) (Cu*L^ku) Om Om lp lu hPpos.le hSpList hSuList ho₁ ho₂
  have hS' : S'⊆S := hS'p.trans hSp
  have hL0 : 0≤L^K₀ := by positivity [show 0≤L by linarith]
  have hLbig : L^K₀≤L^(2*K₀) := pow_le_pow_right₀ hlog (by omega)
  have hb1 : Cp*L^kp≤Cp*L^K₀ := future_coeff_le N h2 hCp.le le_rfl (by unfold K₀; omega)
  have hb2 : Cu*L^ku≤Cu*L^K₀ := future_coeff_le N h2 hCu.le le_rfl (by unfold K₀; omega)
  have hb3 : Om≤(D+C')*L^K₀ := by
    unfold Om
    rw [add_mul]
    exact add_le_add (future_coeff_le N h2 hD.le le_rfl (by unfold K₀; omega)) (future_coeff_le N h2 hC'.le le_rfl (by unfold K₀; omega))
  have hb4 : Cp*L^kp+Cu*L^ku+(lp:ℝ)*(Om+Om)≤Cfinal*L^(2*K₀) := by
    have h := add_le_add (add_le_add hb1 hb2) (mul_le_mul_of_nonneg_left (add_le_add hb3 hb3) (by positivity : 0≤(lp:ℝ)))
    have he : Cp*L^K₀+Cu*L^K₀+(lp:ℝ)*((D+C')*L^K₀+(D+C')*L^K₀)=(Cp+Cu+2*(lp:ℝ)*(D+C'))*L^K₀ := by ring
    rw [he] at h
    refine h.trans (mul_le_mul hFlist hLbig hL0 hF.le)
  refine ⟨S',hS',⟨hS'List.closed,hS'List.avoid,hS'List.bounded,hS'List.speed,hS'List.missing.trans (mul_le_mul_of_nonneg_right hb4 hPpos.le)⟩,?_⟩
  have herr := hErr E hE hET N (by omega) h2 I (Or.inl hI) ht Z hZ
  have hk : E.K N∈({E.K N,nearK E χ N} : Set (Pos→Pos)) := by simp
  have hsc := future_scale_nonneg N h2 (E.ε N) Q.r hQpos.le
  intro back
  let s := if back then sb else sf
  have hs : ∀ i∈S₀,∀ u∈Icc I.a I.b,‖I.dev E Z back u i‖≤s i := by cases back <;> simpa only [s,Bool.false_eq_true,if_false,if_true] using (by assumption : _)
  let z := Z (I.from' back)
  let Hit := FutureActualData.hit E I back z (A*Q.r)
  let Miss := fun i=>I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i
  let Ext := futureExteriorCost E I back z S₀ s
  let Int := futureInternalCost E I back z S₀
  have hcosts :
      (∑ i∈S',∑ j∈(S'.erase i).filter (Hit i),Miss i)≤D*Cl*L^(k+ml)*(scH N*likelihoodScale N*(charge N/scd N^2+scH N)) ∧
      (∑ i∈S',∑ j∈(S'.erase i).filter (Hit i),Ext i)≤D*L^k*(scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*Q.m N*scH N)+scH N*likelihoodScale N*(charge N/scd N^2)) ∧
      (∑ i∈S',∑ j∈(S'.erase i).filter (Hit i),Int i)≤C'*A^2*L^k'*(S4.aStep N*(scH N*Q.m N+Q.r)) := by
    cases back
    · simpa only [Hit,Miss,Ext,Int,s,z,Bool.false_eq_true,if_false,Piece.m,C',k',L,show a+3+4=a+7 by ring] using hCf S' hS' hS'f
    · simpa only [Hit,Miss,Ext,Int,s,z,if_true,Piece.m,C',k',L,show a+3+4=a+7 by ring] using hCb S' hS' hS'b
  have hCpoint (i : Fin N) (hi : i∈S') : I.err E Z back i≤B*L^K₀*(Miss i+Ext i+Int i) := by
    have he := hPC back s hs (E.K N) hk i (hS'p hi)
    change (∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k)≤Cp*L^kp*(Miss i+Ext i+Int i) at he
    have hnn : 0≤(∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k) :=
      sum_nonneg fun k _=>future_fdiff_nonneg I ht' Z _ back i k
    have hcp : 0<Cp*L^kp := mul_pos hCp (pow_pos (zero_lt_one.trans_le hlog) _)
    have hnn' : 0≤Miss i+Ext i+Int i := nonneg_of_mul_nonneg_right (hnn.trans he) hcp
    refine (herr back i).trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_)
    have hc : 2*Cp*L^kp≤B*L^K₀ := future_coeff_le N h2 (by positivity) hcP (by unfold K₀; omega)
    calc
      _ = (2*Cp*L^kp)*(Miss i+Ext i+Int i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hnn'
  have hCsum : ∑ i∈S',I.err E Z back i≤B*L^K₀*(scH N*CPlus (E.ε N) (scH N) (scd N) N) := by
    calc
      _ ≤ ∑ i∈S',2*∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k := sum_le_sum fun i _=>herr back i
      _ = 2*∑ i∈S',∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k := by rw [mul_sum]
      _ ≤ 2*∑ i∈Su,∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hS'u (fun i _ _=>sum_nonneg fun k _=>future_fdiff_nonneg I ht' Z _ back i k)) (by norm_num)
      _ ≤ 2*(Cu*L^ku*(scH N*CPlus (E.ε N) (scH N) (scd N) N)) := mul_le_mul_of_nonneg_left (hUC (E.K N) hk back) (by norm_num)
      _ = (2*Cu*L^ku)*(scH N*CPlus (E.ε N) (scH N) (scd N) N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (future_coeff_le N h2 (by positivity) hcU (by unfold K₀; omega)) hsc.1
  have hCm := hcosts.1.trans (mul_le_mul_of_nonneg_right (future_coeff_le N h2 hDC hcM (show k+ml≤K₀ by unfold K₀; omega)) hsc.2.1)
  have hCe := hcosts.2.1.trans (mul_le_mul_of_nonneg_right (future_coeff_le N h2 hD.le hcE (show k≤K₀ by unfold K₀; omega)) (add_nonneg hsc.2.2.1 hsc.2.2.2.1))
  have hCi := hcosts.2.2.trans (mul_le_mul_of_nonneg_right (future_coeff_le N h2 hCA hcI (show k'≤K₀ by unfold K₀; omega)) hsc.2.2.2.2)
  have hw (i : Fin N) (hi : i∈S') (j : Fin N) (hj : j∈S'.erase i) :
      Q.I E N A I.b (fin I E Z back i) (fin I E Z back j)≤Q.m N/N+(if Hit i j then Cw else 0) :=
    (hWeight E hE hET N (by omega) h2 Q hQ I.b hb (fin I E Z back i) (fin I E Z back j)).2
  have hFin := future_final_scale h2 S' (fun i j=>Q.I E N A I.b (fin I E Z back i) (fin I E Z back j))
    (I.err E Z back) Miss Ext Int Hit (E.ε N) Q.r Cw B K₀ hQpos.le hCw.le hB
    (fun i _=>norm_nonneg _) hw hCpoint hCsum hCm hCe hCi
  refine hFin.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact mul_le_mul_of_nonneg_right hFscale (pow_nonneg (zero_le_one.trans hlog) _)
  · have hmpos : 0≤Q.m N := by unfold Piece.m; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (future_step_scales N h2).2.1.le) (sq_nonneg _)
    have he : scH N*(CPlus (E.ε N) (scH N) (scd N) N+S4.aStep N)*Q.m N+S4.aStep N*Q.r +
          scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*Q.m N*scH N)+scH N*likelihoodScale N*(charge N/scd N^2+scH N)=
          Q.m N*(scH N*CPlus (E.ε N) (scH N) (scd N) N)+S4.aStep N*(scH N*Q.m N+Q.r)+
          scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*Q.m N*scH N)+scH N*likelihoodScale N*(charge N/scd N^2+scH N) := by ring
    change 0≤scH N*(CPlus (E.ε N) (scH N) (scd N) N+S4.aStep N)*Q.m N+S4.aStep N*Q.r + scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*Q.m N*scH N)+scH N*likelihoodScale N*(charge N/scd N^2+scH N)
    rw [he]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hmpos hsc.1) hsc.2.2.2.2) hsc.2.2.1) hsc.2.1

/-- The exact frozen conclusion, including the vacuous cases of
nonpositive reference parameters or negative list coefficient. -/
theorem future_visit_error_proof (χ : ℝ→ℝ) (Bs : ℕ→ℝ) (T pad Cf cf a A : ℝ)
    (ha : 0<a) (hA : 1≤A) (r : RunConst) (Cl : ℝ) (ml m₁ : ℕ)
    (hPoint : FuturePointwiseInput χ T pad Cf cf (a+2) r Cl ml m₁)
    (hSum : FutureForceSumInput χ T pad Cf cf (a+2) r Cl ml m₁) :
    FutureVisitConclusion χ Bs T pad Cf cf a A r Cl ml m₁ := by
  classical
  by_cases hT : 0<T
  · by_cases hp : 0<pad
    · by_cases hcf : 0<cf
      · by_cases hCl : 0≤Cl
        · exact future_visit_error_positive χ Bs T pad Cf cf a A hp hT hcf ha hA r Cl hCl ml m₁ hPoint hSum
        · refine ⟨1,one_pos,0,0,0,2,?_⟩
          intro E hE hET N hN h2 Q hQ hm hr
          refine ⟨∅,fun _=>univ,by simp,by simp,?_⟩
          intro te hte Z hZ hpass R hR j hj I S₀ S hList
          have hP : 0<I.P := by
            change 0 < likelihoodScale N+_
            have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
            exact add_pos_of_pos_of_nonneg hp (Nat.cast_nonneg _)
          have hl : 0 < logScale N := zero_lt_one.trans_le (mid_logScale_one_le N h2)
          have hn : Cl*logScale N^ml*I.P<0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hCl) (pow_pos hl _)) hP
          exact False.elim ((not_lt_of_ge ((Nat.cast_nonneg Sᶜ.card).trans hList.target.missing)) hn)
      · refine ⟨1,one_pos,0,0,0,2,?_⟩
        intro E hE
        exact False.elim (hcf hE.data.c_pos)
    · refine ⟨1,one_pos,0,0,0,2,?_⟩
      intro E hE
      exact False.elim (hp hE.data.pad_pos)
  · refine ⟨1,one_pos,0,0,0,2,?_⟩
    intro E hE hET
    exact False.elim (hT (hET ▸ hE.data.T_pos))

end ChaosF.Proofs
