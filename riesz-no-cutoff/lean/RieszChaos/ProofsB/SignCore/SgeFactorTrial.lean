module

public import RieszChaos.ProofsB.SignCore.SgeFactorScale
public import RieszChaos.ProofsB.SignCore.SgePathTarget
public import RieszChaos.ProofsB.SignCore.SgeFloor

@[expose] public section

open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The coordinate factor from the path and symbol bounds on one neighbourhood. -/
theorem sge_factor_trial (D : CutTrial) {r N₀ M n m : ℕ} {κ δ δ₀ : ℝ}
    (hk : 0 ≤ κ) (hk' : κ ≤ predictionKappa) (a : Fin r → Fin 3)
    (w : SgqWeight (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀) (sgmW κ m))
    (hpath : ∀ e (v : Bool), SgeFactorPath (sgmU δ δ₀) (sgmW κ m) M e
      (fun p : SgmPar D r N₀ => sgeMarkPath n p e
        (if v then sgaLeft (p.blocks e) else sgaRight (p.blocks e))))
    (hsm : ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ContDiff ℝ ∞ (D.a N t))
    {C : ℝ} (hC : 0 ≤ C)
    (hjet : ∀ (p : SgmPar D r N₀) (e : Fin r) (k : Fin p.N),
      k = sgaLeft (p.blocks e) ∨ k = sgaRight (p.blocks e) →
      ∀ x ∈ sgmU δ δ₀ p, ∀ j ≤ M+1,
      ‖iteratedFDeriv ℝ j (D.a p.N (flowClamp D.T (p.s+p.u e)))
        (predictedPath D.α D.χ D.row D.flow.Φ n p.s p.N
          (sgaLeft (p.blocks e)) (sgaRight (p.blocks e)) k (p.u e) (sgmZ p x))‖ ≤ C * (p.N : ℝ)^κ) :
    SgqFactor M (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀) (sgmW κ m) (sgmBeta κ)
      (fun e p x => ((p.N : ℝ)^κ)⁻¹ * sgmSym n a e p x) := by
  let b (p : SgmPar D r N₀) := signBPrime D.row p.N
  let h (p : SgmPar D r N₀) := signH D.row p.N
  let q (p : SgmPar D r N₀) := (p.N : ℝ)^κ
  let F (e : Fin r) (v : Bool) (p : SgmPar D r N₀) :=
    sgeMarkPath n p e (if v then sgaLeft (p.blocks e) else sgaRight (p.blocks e))
  let G (e : Fin r) (p : SgmPar D r N₀) (z : Phase) :=
    (q p)⁻¹ * D.a p.N (flowClamp D.T (p.s+p.u e)) (unscalePhase (b p) (h p) z) (a e)
  have hb (p : SgmPar D r N₀) : 0 < b p := signBPrime_pos' D.row p.hN.2
  have hh (p : SgmPar D r N₀) : 0 < h p ∧ h p ≤ 1 :=
    ⟨signH_pos D.row p.hN.2, signH_le_one D.hrow p.hN.2⟩
  have hui (p : SgmPar D r N₀) : b p / h p ≤ 1 := by
    apply (div_le_one (hh p).1).mpr
    have hsc := signBPrime_le_signB_le_signH D.row D.hrow p.hN.2
    exact hsc.1.trans hsc.2
  have hq (p : SgmPar D r N₀) : 1 ≤ q p := Real.one_le_rpow (by exact_mod_cast p.hN.2) hk
  have hβ (p : SgmPar D r N₀) : 0 ≤ sgmBeta κ p ∧ sgmBeta κ p ≤ 1 := by
    obtain ⟨hlo,hhi⟩ := sge_beta_bounds D.hrow p.hN.2 hk hk'
    exact ⟨(Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hlo, hhi⟩
  have houter (e : Fin r) (v : Bool) : SgeFactorOuter (sgmU δ δ₀) (sgmBeta κ) M (F e v) (G e) := by
    apply sge_factor_scale (b := b) (h := h) (q := q) (a := fun p => D.a p.N (flowClamp D.T (p.s+p.u e)))
      (fun _ => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (a e))
    · intro p
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by
        simpa [PiLp.proj, PiLp.projₗ] using (PiLp.norm_apply_le z (a e)))
    · exact hb
    · exact hh
    · intro p
      exact ⟨hui p, le_mul_of_one_le_left (div_nonneg (hb p).le (hh p).1.le) (hq p)⟩
    · exact fun p => zero_lt_one.trans_le (hq p)
    · exact fun p => hsm _ p.hN.2 _ (flowClamp_mem D.hT _)
    · refine ⟨C,hC,fun p x hx j hj => ?_⟩
      dsimp [F,sgeMarkPath]
      rw [unscalePhase_scalePhase (hb p).ne' (hh p).1.ne']
      apply hjet p e _ _ x hx j hj
      cases v <;> simp
  have hdiff := sge_factor_difference w hβ (fun e => hpath e true) (fun e => hpath e false)
    (fun e => houter e true) (fun e => houter e false)
  have heq : (fun e p x => G e p (F e true p x) - G e p (F e false p x)) =
      (fun e p x => (q p)⁻¹ * sgmSym n a e p x) := by
    funext e p x
    have hb' : signBPrime D.row p.N ≠ 0 := (hb p).ne'
    have hh' : signH D.row p.N ≠ 0 := (hh p).1.ne'
    simp only [F,G,b,h,sgeMarkPath,ite_true,Bool.false_eq_true,ite_false,
      unscalePhase_scalePhase hb' hh',sgmSym,mul_sub]
  exact heq ▸ hdiff

#print axioms sge_factor_trial

end RieszChaos.ProofsB
