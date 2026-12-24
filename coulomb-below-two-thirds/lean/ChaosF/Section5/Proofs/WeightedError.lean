module
public import ChaosF.Section5.Proofs.WeightedFinalAssembly
public import ChaosF.Section5.Proofs.FutureVisitError
public import ChaosF.Section5.Proofs.VisitRows

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

def WeightedErrorConclusion (χ : ℝ→ℝ) (Bs : ℕ→ℝ) (T pad Cf cf a A : ℝ)
    (r : RunConst) (Cl : ℝ) (ml m₁ : ℕ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧ ∀ back,
          ∑ i ∈ S₁, ∑ j ∈ S₁.erase i, Q.U N / Q.ell * Q.I E N A I.b (fin I E Z back i) (fin I E Z back j) * I.err E Z back i ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

set_option maxHeartbeats 750000 in
/-- The exact statement w:all. Uses w:gain and the unweighted
S:lin theorem as explicit inputs, with the checked visit-row theorem. -/
theorem weighted_error_proof (χ : ℝ→ℝ) (Bs : ℕ→ℝ) (T pad Cf cf a A : ℝ)
    (ha : 0<a) (hA : 1≤A) (r : RunConst) (Cl : ℝ) (ml m₁ : ℕ)
    (hFuture : FutureVisitConclusion χ Bs T pad Cf cf a A r Cl ml m₁)
    (hSum : FutureForceSumInput χ T pad Cf cf (a+1) r Cl ml m₁) :
    WeightedErrorConclusion χ Bs T pad Cf cf a A r Cl ml m₁ := by
  classical
  by_cases hT : 0<T
  swap
  · refine ⟨1,one_pos,0,0,0,1,one_pos,2,?_⟩
    intro E hE hET
    exact False.elim (hT (hET ▸ hE.data.T_pos))
  obtain ⟨Cfut,hCfut,kf,mf,mtf,Nf,hFut⟩ := hFuture
  obtain ⟨Cu,hCu,ku,mu,mtu,Nu,hS⟩ := hSum
  obtain ⟨D,hD,k,Nd,hRows⟩ := visit_rows_proof Bs T pad Cf cf (a+2) A (by linarith) hA
  obtain ⟨mte,Nt,hTest⟩ := future_tested_endpoint T pad Cf cf (a+1) hT
  obtain ⟨Nr,hRadius⟩ := future_enlarged_radius 1 (by norm_num)
  obtain ⟨Ne,hErr⟩ := err_le_fdiff_proof T pad Cf cf
  obtain ⟨Np,hPart⟩ := partition_lengths_proof T hT
  obtain ⟨Nsf,hAbsorbF⟩ := weighted_log_absorb (44*Cfut) kf
  obtain ⟨Nsu,hAbsorbU⟩ := weighted_log_absorb (56*D*Cu) (k+ku)
  let C := 1+Cfut+Cu+2*(mu:ℝ)*D
  let K := max kf (max ku k)
  let M := max mf mu
  let mt := max mtf (max mtu mte+1)
  refine ⟨C,by unfold C; positivity,K,M,mt,1/60,by norm_num,
    max Nf (max Nu (max Nd (max Nt (max Nr (max Ne (max Np (max Nsf Nsu))))))),?_⟩
  intro E hE hET N hN h2 Q hQ
  have hlog : 1≤logScale N := mid_logScale_one_le N h2
  have hPscale := weighted_piece_scales N h2 E.β hE.beta Bs Q hQ
  obtain ⟨hW,hWb,hrQ,haQ,hra,hρa⟩ := weighted_piece_factor N h2 Bs Q hQ
  have hP : 1≤likelihoodScale N := by unfold likelihoodScale; exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hC : 0<C := by unfold C; positivity
  have hCf : Cfut≤C := by
    unfold C
    have : 0≤2*(mu:ℝ)*D := by positivity
    linarith
  have hCu' : Cu+2*(mu:ℝ)*D≤C := by unfold C; linarith
  have hCpow : Cfut*logScale N^kf≤C*logScale N^K := future_coeff_le N h2 hCfut.le hCf (by unfold K; omega)
  have hPart' := hPart N (by omega)
  by_cases hsmall : Q.m N≤1
  · have hrh : Q.r≤scH N := by
      have hd := hRadius N (by omega) h2 Q.r hrQ hsmall
      rw [one_mul] at hd
      exact hd.trans (future_step_scales N h2).2.2.2.2.2.2.1
    apply weighted_tested_enlarge h2 (show mtf≤mt by unfold mt; omega) (hFut E hE hET N (by omega) h2 Q hQ hsmall hrh)
    intro Z te hF R hR j hj I S₀ S hList
    obtain ⟨S',hsub,hList',hBound⟩ := hF R hR j hj S₀ S hList
    refine ⟨S',hsub,⟨hList'.closed,hList'.avoid,fun i hi=>(hList'.bounded i hi).trans (by unfold M; omega),hList'.speed,?_⟩,?_⟩
    · have hI : 0≤I.P := by change 0≤likelihoodScale N+_; positivity
      exact hList'.missing.trans (mul_le_mul_of_nonneg_right hCpow hI)
    intro back
    let W := Q.U N/Q.ell
    let B := scH N*(CPlus (E.ε N) (scH N) (scd N) N+S4.aStep N)*Q.m N+S4.aStep N*Q.r+
      scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*Q.m N*scH N)+scH N*likelihoodScale N*(charge N/scd N^2+scH N)
    calc
      _ = W*(∑ i∈S',∑ j∈S'.erase i,Q.I E N A I.b (fin I E Z back i) (fin I E Z back j)*I.err E Z back i) := by unfold W; simp_rw [mul_assoc,←mul_sum]
      _ ≤ W*(Cfut*logScale N^kf*B) := mul_le_mul_of_nonneg_left (hBound back) hW.le
      _ = Cfut*logScale N^kf*(W*B) := by ring
      _ ≤ Cfut*logScale N^kf*(44*(likelihoodScale N*scH N*(N:ℝ)^(-1/30:ℝ))) := mul_le_mul_of_nonneg_left hPscale.2 (by positivity [show 0≤logScale N by linarith])
      _ = (44*Cfut)*logScale N^kf*(likelihoodScale N*scH N*(N:ℝ)^(-1/30:ℝ)) := by ring
      _ ≤ _ := by simpa only [neg_div] using hAbsorbF N (by omega) h2
  · have hlarge : 1≤Q.m N := le_of_lt (lt_of_not_ge hsmall)
    let P := fun (t : ℝ) (w : Config N)=>∃ O : Finset (Fin N),(O.card:ℝ)≤D*logScale N^k*likelihoodScale N ∧
      ∀ i,∑ j∈Oᶜ.erase i,Q.I E N A t (w i) (w j)≤D*logScale N^k*(1+Q.m N)
    have hPG : ∀ t∈Icc 0 T,∃ G : Set (Config N),SampleGood (a+1+1) 1 (productLaw E.f t N) G ∧ ∀ w∈G,P t w := by
      intro t ht
      obtain ⟨G,hG,hprop⟩ := hRows E hE hET N (by omega) h2 Q hQ t ht
      refine ⟨G,by simpa only [show a+1+1=a+2 by ring] using hG,?_⟩
      intro w hw
      obtain ⟨O,hO,hRow,_,_⟩ := hprop w hw
      exact ⟨O,hO,hRow⟩
    have hEnd := hTest E hE hET N (by omega) h2 P hPG
    have hSum' := hS E hE hET N (by omega) h2
    have hAll := tested_and_proof h2 (show a+1≤a+1 by rfl) hSum' hEnd hP
    obtain ⟨F,G,hF,hG,hProp⟩ := hAll
    refine ⟨F,G,hF.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1≤N by omega)) (show max mtu mte+1≤mt by unfold mt; omega)),hG,?_⟩
    intro te hte Z hZ hpass
    obtain ⟨hSum'',hEnd'⟩ := hProp te hte Z hZ hpass
    intro R hR j hj I S₀ S hList
    obtain ⟨_,_,_,_,_,hL,_,_,_⟩ := hPart'
    obtain ⟨hI,ht,hPI,hPpos,hia,hib⟩ := future_run_inner h2 hET hT (by simpa only [hET] using hte) hL R j hj
    change I.a=startOf (innerLen T N) j at hia
    change I.b=endOf (innerLen T N) te j at hib
    have ht' : I.InTime E.T := by rw [hET]; exact ht
    have hb : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
    have hEnd'' (back : Bool) : P I.b (fin I E Z back) := by
      have he := hEnd' j hj back
      have hw : fin I E Z back = (fun i=>E.φ (endOf (innerLen T N) te j)
        (if back then endOf (innerLen T N) te j else startOf (innerLen T N) j)
        (Z (if back then endOf (innerLen T N) te j else startOf (innerLen T N) j) i)) := by
        funext i; simp only [fin,Step.ref,Env.bar,Step.from',hia,hib]
      rw [hw,hib]
      exact he
    obtain ⟨Su,hSu,hSuList,hUC⟩ := hSum'' R hR j hj S₀ S hList
    obtain ⟨Of,hOf,hRf⟩ := hEnd'' false
    obtain ⟨Ob,hOb,hRb⟩ := hEnd'' true
    let O := Of∪Ob
    obtain ⟨S',hsub,hO,hMiss,hClose,hAvoid,hBound,hSpeed⟩ := future_component_omit I Z (Cu*logScale N^ku) mu Su O hSuList
    have hOf' := hO.mono_right (show Of⊆O from subset_union_left)
    have hOb' := hO.mono_right (show Ob⊆O from subset_union_right)
    have hcard : (O.card:ℝ)≤(Of.card:ℝ)+Ob.card := by exact_mod_cast card_union_le Of Ob
    have hcard' : (O.card:ℝ)≤2*D*logScale N^k*I.P := by
      refine hcard.trans ((add_le_add hOf hOb).trans ?_)
      calc
        _ = 2*D*logScale N^k*likelihoodScale N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPI (by positivity [show 0≤logScale N by linarith])
    have hMiss' : (S'ᶜ.card:ℝ)≤C*logScale N^K*I.P := by
      have hc := future_coeff_le N h2 hCu.le le_rfl (show ku≤K by unfold K; omega)
      have hd := future_coeff_le N h2 (show 0≤2*(mu:ℝ)*D by positivity) le_rfl (show k≤K by unfold K; omega)
      refine hMiss.trans ?_
      calc
        _ ≤ Cu*logScale N^ku*I.P+(mu:ℝ)*(2*D*logScale N^k*I.P) := add_le_add_right (mul_le_mul_of_nonneg_left hcard' (by positivity)) _
        _ = (Cu*logScale N^ku+2*(mu:ℝ)*D*logScale N^k)*I.P := by ring
        _ ≤ (Cu*logScale N^K+2*(mu:ℝ)*D*logScale N^K)*I.P := mul_le_mul_of_nonneg_right (add_le_add hc hd) hPpos.le
        _ = (Cu+2*(mu:ℝ)*D)*logScale N^K*I.P := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCu' (by positivity [show 0≤logScale N by linarith])) hPpos.le
    refine ⟨S',hsub.trans hSu,⟨hClose,hAvoid,fun i hi=>(hBound i hi).trans (by unfold M; omega),hSpeed,hMiss'⟩,?_⟩
    intro back
    have hRow (i : Fin N) (hi : i∈S') :
        ∑ j∈S'.erase i,Q.I E N A I.b (fin I E Z back i) (fin I E Z back j)≤D*logScale N^k*(1+Q.m N) := by
      have hNonneg (j : Fin N) : 0≤Q.I E N A I.b (fin I E Z back i) (fin I E Z back j) := by
        unfold Piece.I
        have hm : 0≤Q.m N := by unfold Piece.m; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (future_step_scales N h2).2.1.le) (sq_nonneg _)
        obtain ⟨hv₀,hvv,hv,hvt⟩ := visit_lag_params N h2 Q.v₀ Q.v hQ.lag
        have hn : 0<Q.ell := lt_min one_pos (div_pos hrQ hv)
        refine add_nonneg (div_nonneg hm (Nat.cast_nonneg _)) (mul_nonneg (inv_nonneg.mpr hrQ.le) ?_)
        exact intervalIntegral.integral_nonneg hvv (fun u _=>by split_ifs <;> positivity)
      cases back
      · have hinc : S'⊆Ofᶜ := fun j hj=>mem_compl.mpr (fun ho=>disjoint_left.mp hOf' hj ho)
        exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hinc) (fun j _ _=>hNonneg j)).trans (hRf i)
      · have hinc : S'⊆Obᶜ := fun j hj=>mem_compl.mpr (fun ho=>disjoint_left.mp hOb' hj ho)
        exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hinc) (fun j _ _=>hNonneg j)).trans (hRb i)
    have hErr' := hErr E hE hET N (by omega) h2 I (Or.inl hI) ht Z hZ
    have hk : E.K N∈({E.K N,nearK E χ N}:Set (Pos→Pos)) := by simp
    have hUU : (∑ i∈S',I.err E Z back i)≤2*Cu*logScale N^ku*(scH N*CPlus (E.ε N) (scH N) (scd N) N) := by
      calc
        _ ≤ ∑ i∈S',2*∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k := sum_le_sum fun i _=>hErr' back i
        _ = 2*∑ i∈S',∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k := by rw [mul_sum]
        _ ≤ 2*∑ i∈Su,∑ k∈univ.erase i,I.fdiff E Z (E.K N) back i k := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>sum_nonneg fun k _=>future_fdiff_nonneg I ht' Z _ back i k)) (by norm_num)
        _ ≤ 2*(Cu*logScale N^ku*(scH N*CPlus (E.ε N) (scH N) (scd N) N)) := mul_le_mul_of_nonneg_left (hUC (E.K N) hk back) (by norm_num)
        _ = _ := by ring
    have hh := weighted_large_row S' (fun i j=>Q.I E N A I.b (fin I E Z back i) (fin I E Z back j))
      (I.err E Z back) (Q.U N/Q.ell) (D*logScale N^k*(1+Q.m N)) _ hW.le (by positivity [show 0≤logScale N by linarith]) (fun _ _=>norm_nonneg _) hRow hUU
    refine hh.trans ?_
    calc
      _ = (2*D*Cu)*logScale N^(k+ku)*((Q.U N/Q.ell)*(1+Q.m N)*(scH N*CPlus (E.ε N) (scH N) (scd N) N)) := by rw [pow_add]; ring
      _ ≤ (2*D*Cu)*logScale N^(k+ku)*(28*(likelihoodScale N*scH N*(N:ℝ)^(-1/30:ℝ))) :=
        mul_le_mul_of_nonneg_left (hPscale.1 hlarge) (by positivity [show 0≤logScale N by linarith])
      _ = (56*D*Cu)*logScale N^(k+ku)*(likelihoodScale N*scH N*(N:ℝ)^(-1/30:ℝ)) := by ring
      _ ≤ _ := by simpa only [neg_div] using hAbsorbU N (by omega) h2

end ChaosF.Proofs
