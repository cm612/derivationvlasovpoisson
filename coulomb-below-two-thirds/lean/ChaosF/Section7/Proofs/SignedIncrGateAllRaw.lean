module
public import ChaosF.Section6.Proofs.RestoreLrow

public import ChaosF.Section7.Proofs.SignedIncrGateCorrection
public import ChaosF.Section6.Proofs.Guards

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped NNReal

/-- One witness of a positive multiplier makes the predictor raw on
every subsequent unit offset array. The row replacement cost is paid
with the same coarse inverse-cube budget. -/
theorem signed_incr_gate_all_raw {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ζ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) {K : ℝ≥0}
    (hLip : LipschitzWith K F.P.φ) (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S)
    (i j : Fin N) (hi : i ∈ S) (hΛ : 0 ≤ Λ) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hξ : ∀ k, ‖ξ k‖ ≤ 1) (hζ : ∀ k, ‖ζ k‖ ≤ 1) (hR : 0< scRf N) (hτ : 0< scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (hVU : scYv N ≤ scUv N)
    (hm : 0 < F.mult s (shift Zh ζ) i j)
    (hsmall : let B := max 0 (Bs 0); let C := 500*max 0 (Bs 1)+168*(K:ℝ)*B
      let E := 162000+8400*(K:ℝ)
      gz 1 N*(2*gz (-3) N+(15625000+2*B*(1000+125000*E)+250000*C)*Λ/gz 2 N+4*Cf*scTau N^2) ≤ 1) :
    let Z := shift Zh ξ
    F.den s Z i j=1 ∧ ∀ t ∈ Icc s F.θ,
      ‖(F.corr s Z i j t).1‖ ≤ scRf N*gz (-1) N ∧
      ‖(F.corr s Z i j t).2‖ ≤ scRf N*gz (-1) N/scTau N := by
  dsimp only at hsmall ⊢
  let Z := shift Zh ξ
  let R := scRf N
  let δ := scTau N
  let B := max 0 (Bs 0)
  let C := 500*max 0 (Bs 1)+168*(K:ℝ)*B
  let E := 162000+8400*(K:ℝ)
  let G := gz (-3) N+B*((1000+125000*E)/gz 2 N*Λ)+C*(125000/gz 2 N*Λ)+2*Cf*δ^2
  have hn : 0< N := lt_of_lt_of_le (by decide : 0<2) h.two
  have hz1 := guard_gz_pos N hn 1
  have hz2 := guard_gz_pos N hn 2
  have hCf := h.env.data.C_pos.le
  have hG : 0 ≤ G := by
    have hg0 := (guard_gz_pos N hn (-3)).le
    unfold G B C E
    positivity
  have hRf : R ≤ scYf N := by unfold R; linarith
  have hRv : R ≤ scYv N := by unfold R; linarith
  have hLrow₀ := signed_incr_gate_Lrow_sum s Zh ζ P Bs T pad Cf cf A Λ h hP S hS i j hi
    hexp hζ hR hτ hf hy hu hm
  have hBw := signed_incr_coarse_row_sum s Zh ζ P Bs T pad Cf cf A Λ h hP S hS i j hi
    hexp hζ hR hτ hf hy hu hm
  let I := (Finset.univ.erase i).erase j
  have hLrow : (∑ k ∈ I,F.Lrow s Z i k) ≤ (1000+125000*E)/gz 2 N*Λ := by
    have hrow (k : Fin N) : F.Lrow s Z i k ≤ F.Lrow s (shift Zh ζ) i k+
        E*F.Bw s Zh (Icc F.α F.θ) i k := by
      have hh := restore_Lrow_price s Zh ξ ζ P Bs T pad Cf cf h hP hLip hexp hξ hζ i k hR hτ hRf hRv hVU
      have hle := (le_abs_self _).trans hh
      unfold Z E
      linarith
    refine (Finset.sum_le_sum (fun k _ => hrow k)).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    exact (add_le_add hLrow₀ (mul_le_mul_of_nonneg_left hBw (by unfold E; positivity))).trans_eq
      (by field_simp [hz2.ne'] <;> ring)
  have hmom (t : ℝ) (ht : t ∈ Icc s F.θ) : δ*‖(F.corr s Z i j t).2‖ ≤ R*G := by
    have hh := signed_incr_gate_partial_impulse s Zh ξ P Bs T pad Cf cf A Λ h hP hLip S hS i j hi
      hexp hξ hR hτ hRf hRv hVU t ht
    dsimp only at hh
    refine hh.trans ?_
    change R*gz (-3) N+B*R*(∑ k ∈ (Finset.univ.erase i).erase j,F.Lrow s Z i k)+
      C*R*(∑ k ∈ (Finset.univ.erase i).erase j,F.Bw s Zh (Icc F.α F.θ) i k)+2*Cf*R*δ^2 ≤ _
    calc
      _ ≤ R*gz (-3) N+B*R*((1000+125000*E)/gz 2 N*Λ)+C*R*(125000/gz 2 N*Λ)+2*Cf*R*δ^2 := by
        unfold B C
        gcongr
      _ = _ := by unfold G B C; ring
  have hgam := guard_gamma_from_impulse s Z P Bs T pad Cf cf h i j G hG hR hτ hmom
  have hbeta := (guard_beta_bound s Zh ξ P Bs T pad Cf cf h hexp hξ i j hR hτ).trans
    (mul_le_mul_of_nonneg_left hBw (by norm_num : (0:ℝ) ≤ 125))
  have htot : gz 1 N*(F.beta s Z i j+F.gam s Z i j) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hbeta hgam) hz1.le).trans ?_
    convert hsmall using 1
    unfold G B C E δ
    ring
  have hb0 : 0 ≤ F.beta s Z i j := by
    unfold Pred.beta
    exact Finset.sum_nonneg fun k _ => mul_nonneg (by unfold charge; positivity)
      (intervalIntegral.integral_nonneg h.mem.2 fun u _ => by positivity)
  have hgb : F.gam s Z i j ≤ gz (-1) N := by
    have hh := (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hb0 : F.gam s Z i j ≤ F.beta s Z i j+F.gam s Z i j) hz1.le).trans htot
    have hgo : F.gam s Z i j ≤ 1/gz 1 N := (le_div_iff₀ hz1).2 (by rw [mul_comm (F.gam s Z i j)]; exact hh)
    have he : 1/gz 1 N=gz (-1) N := by
      have hr := guard_gz_div N hn 0 1
      simpa [gz] using hr
    exact hgo.trans_eq he
  exact ⟨max_eq_left htot,guard_raw_corr s Z P Bs T pad Cf cf h i j hR hτ hgb⟩

end ChaosF.S7
