module
public import ChaosF.Section5.Proofs.MidTransportPair
public import ChaosF.Section4.StepDefs
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.S5
open MeasureTheory Set Classical
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
theorem mid_transport_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∀ I : Step N, I.InTime T →
      ∀ (Z : ℝ → Config N) (S : Finset (Fin N)),
        I.work E (midK χ Kt N) S (I.ref E Z false) = pairSum S (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.a) (Z I.a) -
          pairSum S (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b) (I.ref E Z false I.b) +
          ∫ u in I.a..I.b, pairSum S (primitiveBS E.s E.f E.φ (midK χ Kt N) N (scTau N) u) (I.ref E Z false u) := by
  by_cases hp : 0<pad
  · obtain ⟨N₀,hN₀⟩ := Proofs.visit_tau_small (pad/2) (by positivity)
    refine ⟨N₀,?_⟩
    intro E hE hT N hN h2 Kt hKt I hI Z S
    let τ := scTau N
    let ρ := scRho N
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hτ : 0<τ := Real.rpow_pos_of_pos hn _
    have hρ : 0<ρ := Real.rpow_pos_of_pos hn _
    let K := midK χ Kt N
    have hodd (x : Pos) : Kt (-x)= -Kt x := by
      obtain ⟨g,hg⟩ := hKt.radial
      rw [hg (-x),hg x,norm_neg,smul_neg]
    have hKc : Continuous K := Proofs.mid_radialForce_cont χ hχ Kt hKt.smooth.continuous τ
    have hKodd : ∀ x,K (-x)= -K x := Proofs.mid_radialForce_odd χ Kt hodd τ
    let M := max 0 (Bs 0)*ρ⁻¹^2
    have hM : 0≤M := by positivity
    have hKb (x : Pos) : ‖K x‖≤M := by
      have hh := hKt.bounds 0 x
      rw [norm_iteratedFDeriv_zero] at hh
      norm_num at hh
      have hsum : 0<ρ+‖x‖ := by positivity
      have he : (ρ+‖x‖)^(-2:ℝ) = ((ρ+‖x‖)^2)⁻¹ := by
        rw [Real.rpow_neg hsum.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
      have hKtb : ‖Kt x‖≤M := by
        refine hh.trans ?_
        calc
          _ ≤ max 0 (Bs 0)*((ρ+‖x‖)^2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ ≤ max 0 (Bs 0)*(ρ^2)⁻¹ := mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) (by gcongr; exact le_add_of_nonneg_right (norm_nonneg x))) (le_max_left _ _)
          _ = M := by unfold M; rw [inv_pow]
      unfold K midK radialForce
      rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans hKtb
    have hIB : I.b≤E.T := by rw [hT]; exact hI.stop
    let F := fun i j (t : ℝ)=>charge N*centredS E.s E.f K t (I.ref E Z false t i) (I.ref E Z false t j)
    let B := fun i j (t : ℝ)=>primitiveBS E.s E.f E.φ K N τ t (I.ref E Z false t i) (I.ref E Z false t j)
    let Pₐ := fun i j=>primitivePS E.s E.f E.φ K N τ I.a (Z I.a i) (Z I.a j)
    let Pᵦ := fun i j=>primitivePS E.s E.f E.φ K N τ I.b (I.ref E Z false I.b i) (I.ref E Z false I.b j)
    have hpair (i j : Fin N) : IntervalIntegrable (F i j) volume I.a I.b ∧
        IntervalIntegrable (B i j) volume I.a I.b ∧ (∫ t in I.a..I.b,F i j t)=Pₐ i j-Pᵦ i j+∫ t in I.a..I.b,B i j t := by
      exact Proofs.mid_transport_pair hE hI.start hI.order hIB hτ (hN₀ N hN) K hKc hKodd M hM hKb N (Z I.a i) (Z I.a j)
    have hsF (i : Fin N) : IntervalIntegrable (fun t=>∑ j∈S.filter (fun j=>i<j),F i j t) volume I.a I.b :=
      by
        rw [show (fun t=>∑ j∈S.filter (fun j=>i<j),F i j t)=(∑ j∈S.filter (fun j=>i<j),F i j) by
          funext t; exact (Finset.sum_apply t _ _).symm]
        exact IntervalIntegrable.sum _ (fun j _=>(hpair i j).1)
    have hsB (i : Fin N) : IntervalIntegrable (fun t=>∑ j∈S.filter (fun j=>i<j),B i j t) volume I.a I.b :=
      by
        rw [show (fun t=>∑ j∈S.filter (fun j=>i<j),B i j t)=(∑ j∈S.filter (fun j=>i<j),B i j) by
          funext t; exact (Finset.sum_apply t _ _).symm]
        exact IntervalIntegrable.sum _ (fun j _=>(hpair i j).2.1)
    have hsumF : (∫ t in I.a..I.b,∑ i∈S,∑ j∈S.filter (fun j=>i<j),F i j t)=
        ∑ i∈S,∑ j∈S.filter (fun j=>i<j),∫ t in I.a..I.b,F i j t := by
      rw [intervalIntegral.integral_finsetSum (fun i _=>hsF i)]
      exact Finset.sum_congr rfl fun i _=>intervalIntegral.integral_finsetSum (fun j _=>(hpair i j).1)
    have hsumB : (∫ t in I.a..I.b,∑ i∈S,∑ j∈S.filter (fun j=>i<j),B i j t)=
        ∑ i∈S,∑ j∈S.filter (fun j=>i<j),∫ t in I.a..I.b,B i j t := by
      rw [intervalIntegral.integral_finsetSum (fun i _=>hsB i)]
      exact Finset.sum_congr rfl fun i _=>intervalIntegral.integral_finsetSum (fun j _=>(hpair i j).2.1)
    have hwork : I.work E K S (I.ref E Z false)=∫ t in I.a..I.b,∑ i∈S,∑ j∈S.filter (fun j=>i<j), F i j t := by
      rw [Step.work_eq_vel]
      unfold RepulsiveChaos.pairSum F
      simp only [Finset.mul_sum]
    change I.work E K S (I.ref E Z false)=_
    rw [hwork,hsumF]
    simp_rw [(fun i j=> (hpair i j).2.2),Finset.sum_add_distrib,Finset.sum_sub_distrib]
    change _= (∑ i∈S,∑ j∈S.filter (fun j=>i<j),Pₐ i j)-
        (∑ i∈S,∑ j∈S.filter (fun j=>i<j),Pᵦ i j)+
        ∫ t in I.a..I.b,∑ i∈S,∑ j∈S.filter (fun j=>i<j),B i j t
    rw [hsumB]
  · exact ⟨0,fun E hE=>False.elim (hp hE.data.pad_pos)⟩
end ChaosF.S5
