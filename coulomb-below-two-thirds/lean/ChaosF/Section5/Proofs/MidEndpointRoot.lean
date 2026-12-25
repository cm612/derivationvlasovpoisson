module
public import ChaosF.Section5.Proofs.MidEndpointInputs
public import ChaosF.Section5.Proofs.MidEndpointFamily
public import ChaosF.Section5.Proofs.MidEndpointSum
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
theorem mid_endpoint_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos)
    (hSplit : MidSplitInput) (hPiece : MidPieceEndpointInput) (hInner : FrameInnerListsInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt →
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
          ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₁ S ∧ ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₁ S' →
            |pairSum S' (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b) (Z I.b) - pairSum S' (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b) (fin I E Z false)| ≤
              (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  obtain ⟨Bs',Cs,Ns,hCs,hs⟩ := hSplit χ hχ Bs T pad Cf cf
  obtain ⟨Cl,hCl,ml,Mi,ti,Ni,hi⟩ := hInner χ hχ T pad Cf cf (a+1) (by positivity) r hr
  obtain ⟨Cp,hCp,kp,Mp,tp,hp⟩ := hPiece χ hχ Bs' T pad Cf cf (a+2) (by positivity) r hr Cl ml Mi
  obtain ⟨Nt,hTest⟩ := mid_tested_family (a+1) tp
  obtain ⟨Npart,hpart⟩ := partition_lengths_proof T hT
  let C := 1+Cl+Cs*Cp
  let k := ml+kp+2
  let M := max Mi Mp
  let mt := max ti (tp+1)+1
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,k,M,mt,?_⟩
  intro C' m'
  obtain ⟨dp,hdp,Np,hP⟩ := hp C' m'
  obtain ⟨d,hd,Na,hNa⟩ := mid_piece_sum_absorb Cs dp hCs hdp
  refine ⟨d,hd,Ns+Ni+Np+Nt+Na+Npart,?_⟩
  intro E hE hET N hNN hN Kt hKt
  obtain ⟨n,Qs,hn,hQs,hApprox⟩ := hs E hE hET N (by omega) hN Kt hKt
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hprob : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hlog := mid_logScale_one_le N hN
  have hlog0 := zero_le_one.trans hlog
  obtain ⟨hAbs,hnN⟩ := hNa N (by omega) hN
  have hn' : n≤N := by exact_mod_cast hn.trans hnN
  let P (l : Fin n) (Z : ℝ→Config N) (te : ℝ) : Prop :=
    ∀ R : Run N,R.Valid E Z te pad Cf cf r→∀ j<nSteps (innerLen T N) te,let I := R.inner E Z te j
      ∀ S₀ S : Finset (Fin N),S4.InnerLists I E χ Z (Cl*logScale N^ml) Mi S₀ S→
        ∃ S₁⊆S,I.IsList Z (Cp*logScale N^kp) Mp S₁ ∧
          ∀ S'⊆S₁,I.IsList Z (C'*logScale N^m') Mp S'→
            |pairSum S' ((Qs l).P E N I.b) (Z I.b)-pairSum S' ((Qs l).P E N I.b) (fin I E Z false)|≤
              (N:ℝ)^(-dp)*(likelihoodScale N*scH N)
  have hPall : ∀ l,Tested E (a+2) tp (P l) := fun l=>hP E hE hET N (by omega) hN (Qs l) (hQs l)
  have hFam := hTest E N (by omega) hN n hn' P (by rw [show a+1+1=a+2 by ring]; exact hPall)
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof hN (a:=a) (a':=a+1) (by linarith only [])
    (hi E hE hET N (by omega) hN) hFam hprob
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hpass R hRun j hj I
  obtain ⟨hInner',hPieces⟩ := hAll te hte Z hZ hpass
  obtain ⟨S₀,S,hIL⟩ := hInner' R hRun j hj
  have hL (l : Fin n) := hPieces l R hRun j hj S₀ S hIL
  choose Sl hSl hSlList hSlTest using hL
  obtain ⟨S',hSbase,hSall,hSlist⟩ := mid_list_family I Z S Sl (Cl*logScale N^ml) (Cp*logScale N^kp) Mi Mp hIL.target hSlList
  have hP0 : 0≤I.P := by change 0≤likelihoodScale N+_; positivity [zero_le_one.trans hprob]
  have hLen : Cl*logScale N^ml+n*(Cp*logScale N^kp)≤C*logScale N^k := by
    have h₁ : Cl*logScale N^ml≤Cl*logScale N^k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by unfold k; omega)) hCl.le
    have h₂ : (n:ℝ)*(Cp*logScale N^kp)≤Cs*Cp*logScale N^k := by
      calc
        _ ≤ (Cs*logScale N^2)*(Cp*logScale N^kp) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = Cs*Cp*logScale N^(2+kp) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by unfold k; omega)) (by positivity)
    unfold C
    nlinarith only [h₁,h₂,pow_nonneg hlog0 k]
  have hList' : I.IsList Z (C*logScale N^k) M S' := frame_list_mono hP0 hLen le_rfl hSlist
  refine ⟨S',hList',?_⟩
  intro U hU hUlist
  have hBound (l : Fin n) : I.IsList Z (C'*logScale N^m') Mp U :=
    ⟨hUlist.closed,hUlist.avoid,fun i hi=>(hSlList l).bounded i (hSall l (hU hi)),hUlist.speed,hUlist.missing⟩
  have hF (l : Fin n) : |pairSum U ((Qs l).P E N I.b) (Z I.b)-pairSum U ((Qs l).P E N I.b) (fin I E Z false)|≤(N:ℝ)^(-dp)*(likelihoodScale N*scH N) :=
    hSlTest l U (hU.trans (hSall l)) (hBound l)
  have hte' : te∈Icc 0 T := fdiff_obs_inTime T hN hT te (fdiff_obs_mem T hN hT te (hET ▸ hte))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hl : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  have ht' := fdiff_canon_time T hl hlen.2 te hte' j hj
  have ht : I.b∈Icc 0 T := by
    simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using (show (fdiffCanon T N te j).b∈Icc 0 T from ⟨ht'.start.trans ht'.order,ht'.stop⟩)
  have hPsum := mid_piece_sum_bound U (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b)
    (fun l=>(Qs l).P E N I.b) (fin I E Z false) (Z I.b) ((N:ℝ)^(-3:ℝ)) ((N:ℝ)^(-dp)*(likelihoodScale N*scH N))
    (by positivity) (hApprox I.b ht) hF
  exact hPsum.trans ((add_le_add (mul_le_mul_of_nonneg_right hn (by unfold likelihoodScale scH powScale; positivity)) le_rfl).trans hAbs)

end ChaosF.Proofs
