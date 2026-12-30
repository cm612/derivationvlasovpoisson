module
public import ChaosF.Section7.Proofs.HatMatrixTripleTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000 in
noncomputable def hatMatrixFiveActual {N : ℕ} (F : Pred) (L : Restart N) (third : Bool) (χ : ℝ→ℝ)
    (κ z B : ℝ) :=
  hatMatrixProbeTuple F L χ (κ*z) (fun a=>hatMatrixMask F L B (a 1) (a 0))
    (hatMatrixActualWeight N 3 (fun w=>charge N/z^2*matrixFiveAux F L false third w))

set_option maxHeartbeats 800000 in
theorem hat_matrix_five_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ Cc Cl : ℝ) (mc ml : ℕ) (hκ : 0<κ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (third : Bool),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let U := hatMatrixFiveActual F L third χ κ z ((250000/gz 2 N)*(Cc*logScale N^mc))
      ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧
        curJointLaw F N L.I.a Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
          (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
          ∑ a,w a*U a Z≤2*Real.exp 1*(C*logScale N^m*(N*scTau N^3*L.I.h*dPlus L.I.h N))+2*(k:ℝ)*5*J := by
  obtain ⟨Cp,Dh,hCp,hDh,N₁,hprobe⟩ := hat_matrix_confidence P hP Bs T pad Cf cf κ Cc Cl mc ml hκ χ hχ
  obtain ⟨Cn,hCn,m,N₂,hnear⟩ := matrix_near_price_mean T pad Cf cf
  let A := 16*coarseMassK Cf cf*(8000+400*(1+Cf))
  let B := 32*coarseMassK Cf cf+1
  let D := 256*coarseMassK Cf cf+8
  let K := 1+Cp*Dh * |A| * |B| * |D| *Cn
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,m+4,N₁+N₂+2,?_⟩
  intro F N L third hN hF hOut hpad z hz k hk U
  have hL := hOut.1
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ : 0<z := hε.trans_le hz.1
  have hq : 0≤charge N := by unfold charge; positivity
  have hL' : 1≤logScale N := prc_logScale_ge_one hF.two
  have hlog : 0≤logScale N := zero_le_one.trans hL'
  have ht : L.I.InTime T := ⟨hF.ok.start.trans hL.start,hL.order,
    hL.suffix.trans (hL.stop.trans (hF.ok.stop.trans_eq hF.time)),hL.len⟩
  have hI : L.I.Scales := by
    rcases hL.level with h|h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inl ⟨h.1,h.2.1⟩
  have hh : 0<L.I.h := (miss_step_scales L.I hF.two hI).1
  have hdp : 0<dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  let Dn := Cn*logScale N^m*(charge N*L.I.h*dPlus L.I.h N)
  have hDn : 0≤Dn := by unfold Dn; positivity
  have hA : 0≤A := by unfold A; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le,hF.env.data.C_pos.le]
  have hB : 0≤B := by unfold B; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
  have hD : 0≤D := by unfold D; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
  let μ := curJointMarkLaw F N L.I.a
  obtain ⟨hμ,hμh,hμp,H⟩ := hprobe F N L (by omega) hF hOut 3 z hz
  letI : IsProbabilityMeasure μ := hμ
  let Q := fun w : Fin 5→Phase=>charge N/z^2*matrixFiveAux F L false third w
  let Q' := hatMatrixCoarseMajor N 3 (matrixCoarseWeight F N L.I.a Cf) Q
  obtain ⟨hQm,hQ₀,hQ'm,hQ'f⟩ := hat_matrix_five_major_facts F L false third P Bs T pad Cf cf _ hF hL hpad z
  have hcoef : 0≤charge N/z^2 := div_nonneg hq (sq_nonneg _)
  let m₀ := (charge N/z^2)*Dh*(A*scTau N*scRf N^2*logScale N^2)*
    (B*charge N*scTau N^2*logScale N)*(D*logScale N*charge N)*Dn
  have hm₀ : 0≤m₀ := by unfold m₀; positivity
  have hmean : (∫⁻ w,Q' w ∂(Measure.pi fun _ : Fin 5=>μ))≤ENNReal.ofReal m₀ := by
    have T := hat_matrix_five_concrete_mean F L false third P Bs T pad Cf cf _ hF hL hpad μ (ENNReal.ofReal Dh) hμh hμp
      (charge N/z^2) Dn hcoef (fun z=>hnear F.E N (by omega) hF.two hF.env hF.time L.I hI ht false z)
    refine T.trans_eq ?_
    unfold m₀
    simp only [ENNReal.ofReal_mul (by positivity : 0≤(charge N/z^2)*Dh*(A*scTau N*scRf N^2*logScale N^2)*
        (B*charge N*scTau N^2*logScale N)*(D*logScale N*charge N)),
      ENNReal.ofReal_mul (by positivity : 0≤(charge N/z^2)*Dh*(A*scTau N*scRf N^2*logScale N^2)*(B*charge N*scTau N^2*logScale N)),
      ENNReal.ofReal_mul (by positivity : 0≤(charge N/z^2)*Dh*(A*scTau N*scRf N^2*logScale N^2)),
      ENNReal.ofReal_mul (by positivity : 0≤(charge N/z^2)*Dh),ENNReal.ofReal_mul hcoef]
    unfold A B D
    ac_rfl
  obtain ⟨G,hGm,hGp,hG⟩ := H (hatMatrixActualWeight N 3 Q) hQm hQ₀ Q' hQ'm hQ'f
    (fun w _ hA=>hat_matrix_major_dom N 3 (matrixCoarseWeight F N L.I.a Cf) Q w (Or.inl hA)) m₀ hm₀ hmean k hk
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ w hw J hJ hj
  refine (hG Z hZ w hw J hJ hj).trans ?_
  have hscale : (N:ℝ)^5*(Cp*(z/scRf N)^2*m₀)=
      Cp*Dh*A*B*D*Cn*logScale N^(m+4)*(N*scTau N^3*L.I.h*dPlus L.I.h N) := by
    unfold m₀ Dn charge
    rw [pow_add]
    field_simp [hn.ne',hR.ne',hz₀.ne']
  rw [hscale]
  have hK' : Cp*Dh*A*B*D*Cn≤K := by unfold K; rw [abs_of_nonneg hA,abs_of_nonneg hB,abs_of_nonneg hD]; linarith
  gcongr <;> norm_num

end ChaosF.Proofs
