module
public import ChaosF.Section5.Proofs.AvgEventUnion
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- The two fixed-time averaged pair sums, with the stronger pτ scale
for P and the same confidence as the frozen node. -/
theorem avg_sums_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ Z ∈ G,
        |pairSum Finset.univ (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t) Z| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) ∧
        |pairSum Finset.univ (primitiveBS E.s E.f E.φ (midK χ Kt N) N (scTau N) t) Z| ≤ (N : ℝ) ^ (-c) * likelihoodScale N := by
  obtain ⟨B,hB,hfamily⟩ := avg_shell_family χ hχ Bs
  obtain ⟨N₁,hEvent⟩ := avg_shell_event T pad Cf cf a B ha hB
  obtain ⟨N₂,hLog⟩ := avg_log_absorb
  by_cases hp : 0<pad
  · obtain ⟨N₃,hN₃⟩ := visit_tau_small (pad/2) (by positivity)
    refine ⟨eta,by norm_num [eta],max N₁ (max N₂ N₃),?_⟩
    intro E hE hT N hN h2 Kt hKt t ht
    obtain ⟨J,hJ,P,R,hK,hProps⟩ := hfamily N h2 Kt hKt.smooth hKt.radial hKt.bounds
    let τ := scTau N
    let p := likelihoodScale N
    let K := midK χ Kt N
    let w : Bool → ℝ → ℝ := fun b u=>if b then 1 else 1-u/τ
    let H := fun (j : ℕ) (b : Bool)=>gen_pcI E.s E.f E.φ (P j) t τ (w b)
    let X := fun (k : Fin (J+1) × Bool) (Z : Config N)=>charge N*pairSum Finset.univ (H k.1.val k.2) Z
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hτ : 0<τ := Real.rpow_pos_of_pos hn _
    have hp0 : 0<p := Real.rpow_pos_of_pos hn _
    have hτpad : τ≤pad/2 := hN₃ N (by omega)
    have htW : t∈paddedWindow E.T pad := by rw [hT]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hcov : Icc t (t+τ) ⊆ paddedWindow E.T pad := by
      intro u hu
      rw [hT]
      exact ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    have hw (b : Bool) : Continuous (w b) := by
      cases b
      · exact (pc_weight_props hτ).1
      · exact continuous_const
    have hw1 (b : Bool) (u : ℝ) (hu : u∈Icc 0 τ) : |w b u|≤1 := by
      cases b
      · exact (pc_weight_props hτ).2 u hu
      · norm_num [w]
    have hEall (k : Fin (J+1) × Bool) :
        Measurable (X k) ∧ productLaw E.f t N {Z | avgShellThreshold N≤|X k Z|}≤
          ENNReal.ofReal (Real.exp (-(a+2)*p)) := by
      obtain ⟨hr,hrτ,hPc,hPo,hPb,hPs⟩ := hProps k.1.val k.1.isLt
      exact hEvent E hE hT N (by omega) h2 t ht (R k.1.val) hr hrτ (P k.1.val) hPc hPo hPb hPs (w k.2) (hw k.2) (hw1 k.2)
    obtain ⟨hL1,hL2⟩ := hLog N (by omega) h2
    have hCard : (Fintype.card (Fin (J+1) × Bool):ℝ)≤p := by
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      exact (by linarith : ((J:ℝ)+1)*2≤28*logScale N).trans hL2
    obtain ⟨G,hGm,hGprob,hG⟩ := avg_event_union (productLaw E.f t N) p a (avgShellThreshold N) hp0.le hCard X
      (fun k=>(hEall k).1) (fun k=>(hEall k).2)
    refine ⟨G,⟨hGm,by simpa only [one_mul] using hGprob⟩,?_⟩
    intro Z hZ
    have hPrim (b : Bool) :
        pairSum Finset.univ (fun z z'=>charge N*gen_pcI E.s E.f E.φ K t τ (w b) z z') Z =
          ∑ j : Fin (J+1),X (j,b) Z := by
      have hPb (j : ℕ) (hj : j∈Finset.range (J+1)) : ∃ M : ℝ,∀ x,‖P j x‖≤M :=
        ⟨B/(R j)^2,(hProps j (Finset.mem_range.mp hj)).2.2.2.2.1⟩
      have h := gen_pc_pairSum_pieces hE.data.toDensData hE.vel hE.flow htW hcov hτ hK
        (fun j hj=>(hProps j (Finset.mem_range.mp hj)).2.2.1)
        (fun j hj=>(hProps j (Finset.mem_range.mp hj)).2.2.2.1) hPb (hw b) Z
      change pairSum Finset.univ (fun z z'=>charge N*gen_pcI E.s E.f E.φ K t τ (w b) z z') Z = _ at h
      rw [h]
      let F := fun j : ℕ=>charge N*pairSum Finset.univ (H j b) Z
      have he (j : ℕ) : (N:ℝ)⁻¹*∑ i,∑ j' ∈ Finset.Ioi i,gen_pcI E.s E.f E.φ (P j) t τ (w b) (Z i) (Z j')=F j := by
        unfold F H charge pairSum
        simp only [Finset.filter_lt_eq_Ioi]
      simp_rw [he]
      exact (Fin.sum_univ_eq_sum_range F (J+1)).symm
    have hAll (b : Bool) :
        |pairSum Finset.univ (fun z z'=>charge N*gen_pcI E.s E.f E.φ K t τ (w b) z z') Z|≤
          (N:ℝ)^(-eta)*(p*τ) := by
      rw [hPrim]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hb : (∑ j : Fin (J+1),|X (j,b) Z|)≤∑ _j : Fin (J+1),avgShellThreshold N :=
        Finset.sum_le_sum fun j _=>hG Z hZ (j,b)
      refine hb.trans ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have hJ' : (J:ℝ)+1≤(N:ℝ)^eta := hJ.trans hL1
      have ht0 : 0≤avgShellThreshold N := by unfold avgShellThreshold; positivity
      refine (mul_le_mul_of_nonneg_right hJ' ht0).trans_eq ?_
      unfold avgShellThreshold p τ
      calc
        _ = (N:ℝ)^eta*(N:ℝ)^(-2*eta)*(likelihoodScale N*scTau N) := by ring
        _ = _ := by rw [← Real.rpow_add hn]; congr 2 <;> ring
    refine ⟨hAll false,?_⟩
    have hBsum := hAll true
    change |pairSum Finset.univ (fun z z'=>charge N*gen_pcI E.s E.f E.φ K t τ (fun _=>1) z z') Z|≤_ at hBsum
    rw [avg_constant_weight_B E.s E.f E.φ K t τ hτ Z,abs_mul,abs_of_pos hτ] at hBsum
    apply (le_of_mul_le_mul_left ?_ hτ)
    exact hBsum.trans_eq (by ring)
  · exact ⟨eta,by norm_num [eta],0,fun E hE=>False.elim (hp hE.data.pad_pos)⟩

end ChaosF.Proofs
