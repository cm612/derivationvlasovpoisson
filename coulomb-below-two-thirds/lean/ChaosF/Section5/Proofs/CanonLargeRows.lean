module
public import ChaosF.Gen.KernelPiece
public import ChaosF.Section5.Proofs.CanonRowUnion

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

/-- Weighted primitive for the two canonical-list tests. False selects
P, true selects τB. -/
noncomputable def canonWeight (τ : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  if b then 1 else 1-u/τ

lemma canonWeight_cont (τ : ℝ) (b : Bool) : Continuous (canonWeight τ b) := by
  cases b <;> unfold canonWeight <;> simp <;> fun_prop

lemma canonWeight_bound {τ : ℝ} (hτ : 0<τ) (b : Bool) (u : ℝ) (hu : u∈Icc 0 τ) :
    |canonWeight τ b u|≤1 := by
  cases b
  · exact (pc_weight_props hτ).2 u hu
  · norm_num [canonWeight]

set_option maxHeartbeats 700000 in
/-- Exact weighted large-distance primitive decomposition and signed
row bounds for all retained lists within the prescribed omission budget. -/
theorem canon_large_rows (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ)
    (T pad C c a C' : ℝ) (ha : 0<a) (m' : ℕ) :
    ∃ N₀ : ℕ,∀ E : Env,E.Good pad C c → E.T=T →
      ∀ N : ℕ,N₀≤N → 2≤N → ∀ K : Pos → Pos,ContDiff ℝ (⊤:ℕ∞) K →
      (∃ g : ℝ → ℝ,∀ x,K x=g ‖x‖ • x) →
      (∀ j : ℕ,∀ x,‖iteratedFDeriv ℝ j K x‖≤Bs j*(scRho N+‖x‖)^(-(2+(j:ℝ)))) →
      ∀ t∈Icc 0 T,∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t N) G ∧
        ∀ Z∈G,∀ b : Bool,∀ S : Finset (Fin N),(Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N →
        ∀ i,|∑ j ∈ S.erase i,charge N*gen_pcI E.s E.f E.φ
          (fun x=>radialForce χ K (scTau N) x-radialForce χ (radialForce χ K (scTau N)) (canonR N) x)
          t (scTau N) (canonWeight (scTau N) b) (Z i) (Z j)|≤
        (N:ℝ)^(-1000*eta)*(scH N/muPlus (scH N) N) := by
  obtain ⟨B,hB,hFam⟩ := canon_large_family χ hχ Bs
  obtain ⟨D,hD,N₁,hEvent⟩ := canon_shell_signed T pad C c a B ha hB
  obtain ⟨N₂,hWin⟩ := canonR_window
  obtain ⟨N₃,hLog⟩ := avg_log_absorb
  let A := 14*D*(1+max 0 C')
  have hA : 0≤A := by positivity
  obtain ⟨N₄,hScale⟩ := canon_scale_absorb A (m'+1) hA
  by_cases hp : 0<pad
  · obtain ⟨N₅,hN₅⟩ := visit_tau_small (pad/2) (by positivity)
    refine ⟨max N₁ (max N₂ (max N₃ (max N₄ N₅))),?_⟩
    intro E hE hT N hN h2 K hK hKr hKb t ht
    let τ := scTau N
    let R := canonR N
    let p := likelihoodScale N
    let q := charge N
    let pPlusN := pPlus (scH N) N
    let KL := fun x=>radialForce χ K τ x-radialForce χ (radialForce χ K τ) R x
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hτ : 0<τ := Real.rpow_pos_of_pos hn _
    have hR : 0<R := Real.rpow_pos_of_pos hn _
    obtain ⟨_,hRτ⟩ := hWin N (by omega) h2
    obtain ⟨J,hJ,P,r,hEq,hProp⟩ := hFam N h2 K hK hKr hKb R hR (by linarith)
    let F := fun j b z z'=>q*gen_pcI E.s E.f E.φ (P j) t τ (canonWeight τ b) z z'
    let X := fun b z z'=>q*gen_pcI E.s E.f E.φ KL t τ (canonWeight τ b) z z'
    let Y := Real.sqrt (p*q*τ)
    let V := p*q/R
    let M := D*(Y+V)
    have hτpad : τ≤pad/2 := hN₅ N (by omega)
    have htW : t∈paddedWindow E.T pad := by rw [hT]; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hcov : Icc t (t+τ) ⊆ paddedWindow E.T pad := by
      intro u hu
      rw [hT]
      exact ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    have hEach (k : Fin (J+1) × Bool) :
        (∀ z z',|F k.1.val k.2 z z'|≤D*q/R) ∧
        ∃ G : Set (Config N),MeasurableSet G ∧
          productLaw E.f t N Gᶜ≤ENNReal.ofReal (Real.exp (-(a+2)*p)) ∧
          ∀ Z∈G,∀ i,|∑ j∈Finset.univ.erase i,F k.1.val k.2 (Z i) (Z j)|≤M := by
      obtain ⟨hρr,hRr,hrτ,hPc,hPo,hPb,hPs⟩ := hProp k.1.val k.1.isLt
      exact hEvent E hE hT N (by omega) h2 t ht (r k.1.val) hρr hRr hrτ (P k.1.val) hPc hPo hPb hPs
        (canonWeight τ k.2) (canonWeight_cont τ k.2) (canonWeight_bound hτ k.2)
    choose G hGm hGp hG using fun k=>(hEach k).2
    obtain ⟨_,hL⟩ := hLog N (by omega) h2
    have hCard : (Fintype.card (Fin (J+1) × Bool):ℝ)≤p := by
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      exact (by linarith : ((J:ℝ)+1)*2≤28*logScale N).trans hL
    have hp0 : 0<p := Real.rpow_pos_of_pos hn _
    have hq : 0<q := inv_pos.mpr hn
    obtain ⟨G₀,hG₀m,hG₀p,hG₀⟩ := canon_union_good (productLaw E.f t N) a p hp0.le hCard G hGm hGp
    have hPrim (b : Bool) (z z' : Phase) : X b z z'=∑ j ∈ Finset.range (J+1),F j b z z' := by
      have hb (j : ℕ) (hj : j∈Finset.range (J+1)) : ∃ M : ℝ,∀ x,‖P j x‖≤M :=
        ⟨B/(r j)^2,(hProp j (Finset.mem_range.mp hj)).2.2.2.2.2.1⟩
      unfold X F gen_pcI
      rw [gen_pc_time_integral_sum hE.data.toDensData hE.vel hE.flow htW hcov hEq
        (fun j hj=>(hProp j (Finset.mem_range.mp hj)).2.2.2.1)
        (fun j hj=>(hProp j (Finset.mem_range.mp hj)).2.2.2.2.1) hb (canonWeight_cont τ b) z z',Finset.mul_sum]
    have hpPlusN : p≤pPlusN := by
      unfold pPlusN pPlus muPlus
      have hhc : 0<hc (scH N) N := by rw [canon_hc_exact N h2]; positivity
      exact le_mul_of_one_le_right hp0.le (by linarith [div_nonneg (show 0≤scH N by unfold scH powScale; positivity) hhc.le])
    refine ⟨G₀,⟨hG₀m,by simpa only [one_mul] using hG₀p⟩,?_⟩
    intro Z hZ b S hS i
    have hbound (j : ℕ) (hj : j∈Finset.range (J+1)) :
        |∑ l∈S.erase i,F j b (Z i) (Z l)|≤M+(Sᶜ.card:ℝ)*(D*q/R) := by
      let k : Fin (J+1) × Bool := (⟨j,Finset.mem_range.mp hj⟩,b)
      exact canon_subset_row (fun l=>F j b (Z i) (Z l)) i S (D*q/R) M (by positivity)
        (fun l=>(hEach k).1 _ _) (hG k Z (hG₀ Z hZ k) i)
    change |∑ j∈S.erase i,X b (Z i) (Z j)|≤_
    simp_rw [hPrim]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbound).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have hL0 : 0≤logScale N := (mid_logScale_one_le N h2).trans' zero_le_one
    have hLm : 1≤logScale N^m' := one_le_pow₀ (mid_logScale_one_le N h2)
    have hS' : (Sᶜ.card:ℝ)≤max 0 C'*logScale N^m'*pPlusN :=
      hS.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (hp0.le.trans hpPlusN))
    have hV : V≤pPlusN*q/R := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpPlusN hq.le) hR.le
    have hY : 0≤Y := Real.sqrt_nonneg _
    have hV₀ : 0≤pPlusN*q/R := div_nonneg (mul_nonneg (hp0.le.trans hpPlusN) hq.le) hR.le
    have hC₀ : 0≤max 0 C' := le_max_left _ _
    have hmain : M+(Sᶜ.card:ℝ)*(D*q/R)≤D*(1+max 0 C')*logScale N^m'*(Y+pPlusN*q/R) := by
      have h1 : M≤D*(Y+pPlusN*q/R) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hV) hD.le
      have h2 := mul_le_mul_of_nonneg_right hS' (show 0≤D*q/R by positivity)
      have h3 : D*(1+max 0 C')≤D*(1+max 0 C')*logScale N^m' := le_mul_of_one_le_right (by positivity) hLm
      calc
        _ ≤ D*(Y+pPlusN*q/R)+(max 0 C'*logScale N^m'*pPlusN)*(D*q/R) := add_le_add h1 h2
        _ ≤ D*(1+max 0 C')*logScale N^m'*(Y+pPlusN*q/R) := by
          have hfirst := mul_le_mul_of_nonneg_left hLm (show 0≤D*(Y+pPlusN*q/R) by positivity)
          simp only [mul_one] at hfirst
          have hsecond := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hY : pPlusN*q/R≤Y+pPlusN*q/R)
            (show 0≤max 0 C'*logScale N^m'*D by positivity)
          calc
            _ = D*(Y+pPlusN*q/R)+(max 0 C'*logScale N^m'*D)*(pPlusN*q/R) := by ring
            _ ≤ D*(Y+pPlusN*q/R)*logScale N^m'+(max 0 C'*logScale N^m'*D)*(Y+pPlusN*q/R) := add_le_add hfirst hsecond
            _ = _ := by ring
    refine (mul_le_mul hJ hmain (by positivity) (by positivity)).trans ?_
    have hSc := (hScale N (by omega) h2).2
    unfold A at hSc
    rw [pow_succ] at hSc
    exact (by simpa [Y,pPlusN,p,q,R, mul_left_comm,mul_assoc,mul_comm] using hSc)
  · exact ⟨0,fun E hE=>False.elim (hp hE.data.pad_pos)⟩

end ChaosF.Proofs
