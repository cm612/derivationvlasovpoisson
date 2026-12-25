module
public import ChaosF.Section5.Proofs.PieceIntegralJets
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter CoulombCutoff RepulsiveChaos
open scoped ENNReal
open ChaosF.S3

/-- Uniform frozen-scale derivative estimate, stated directly in the
kernel/lag variables to avoid unrelated imports of the step assembly. -/
theorem piece_derivative_parameters (Bs : ℕ → ℝ) (T pad C c : ℝ) :
    ∃ C' : ℝ, 0<C' ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad C c → E.T=T →
      ∀ N : ℕ, N₀≤N → 2≤N → ∀ t∈Icc 0 T,
      ∀ r v₀ v : ℝ, 0<r → ((v₀=0 ∧ v=scH N) ∨
        (scH N≤v₀ ∧ v₀<v ∧ v≤2*v₀ ∧ v≤scTau N)) →
      ∀ K : Pos → Pos, ContDiff ℝ 3 K → (∀ x,K (-x) = -K x) →
        (∀ j≤3,∀ x,‖iteratedFDeriv ℝ j K x‖≤Bs j*(r^j*(max r (scRho N))^2)⁻¹) →
        (∀ x,2*r<‖x‖ → K x=0) → ∀ z z' : Phase,
        let ell := min 1 (r/v)
        let I := scTau N*r^2+r⁻¹*∫ u in v₀..v,
          if ‖(ref E.φ t u z).1-(ref E.φ t u z').1‖≤12*r then
            ell+min 1 (r+‖(ref E.φ t u z).2-(ref E.φ t u z').2‖) else 0
        let P := fun s : Phase×Phase=>charge N*∫ u in v₀..v,(1-u/scTau N)*centredS E.s E.f K (t+u)
          (ref E.φ t u (z+(scH N • s.1.1,s.1.2))) (ref E.φ t u (z'+(scH N • s.2.1,s.2.2)))
        ContDiff ℝ 3 P ∧ ∀ n≤3,∀ s,‖s‖≤2*ell →
          ‖iteratedFDeriv ℝ n P s‖≤C'*(charge N*r/(max r (scRho N))^2*(ell^n)⁻¹*I) := by
  by_cases hgood : 0<pad ∧ 0<C ∧ 0<c
  · obtain ⟨hpad,hC,hc⟩ := hgood
    obtain ⟨L,hL,hpath⟩ := piece_path_jets C hC.le
    let B₀ := max 0 (max (Bs 0) (max (Bs 1) (max (Bs 2) (Bs 3))))
    let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
    let A := 576*C*L^6+5392*C*D*sp_C0*L^6
    have hD : 0≤D := mul_nonneg hC.le (integral_nonneg fun _=>(Real.exp_pos _).le)
    have hA : 0≤A := by dsimp [A]; positivity [sp_C0_nonneg]
    have hB₀ : 0≤B₀ := le_max_left _ _
    let ε := min (pad/2) (1/(21*max 1 C))
    obtain ⟨N₀,hN₀⟩ := visit_tau_small ε (lt_min (by positivity) (div_pos one_pos (by positivity)))
    refine ⟨A*B₀+1,by positivity,N₀,?_⟩
    intro E hE hT N hN h2 t ht r v₀ v hr hLag K hK hKodd hKb hSupp z z'
    let τ := scTau N
    let ell := min 1 (r/v)
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hτ : 0<τ := Real.rpow_pos_of_pos hn _
    have hh : 0<scH N := Real.rpow_pos_of_pos hn _
    obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := visit_lag_params N h2 v₀ v hLag
    have hhv : scH N≤v := by
      rcases hLag with ⟨_,heq⟩ | ⟨h₁,h₂,_,_⟩
      · rw [heq]
      · exact h₁.trans h₂.le
    have he : 0<ell := lt_min one_pos (div_pos hr hv)
    have he1 : ell≤1 := min_le_left _ _
    have hvr : v*ell≤r := by rw [mul_comm]; exact (le_div_iff₀ hv).mp (min_le_right _ _)
    have hτε : τ≤ε := hN₀ N hN
    have hτpad := hτε.trans (min_le_left _ _)
    have hsm : max 1 C*τ≤1/21 := by
      have h := (le_div_iff₀ (show 0<21*max 1 C by positivity)).mp (hτε.trans (min_le_right _ _))
      nlinarith
    have hτ1 : τ≤1 := by nlinarith [mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) C) hτ.le]
    have ht' : t∈Icc 0 E.T := by rwa [hT]
    have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    have hwin (σ : ℝ) (hσ : σ∈Icc (0:ℝ) 1) : t+v*σ∈Icc (-pad/2) (E.T+pad/2) := by
      exact ⟨by nlinarith [ht'.1,mul_nonneg hv.le hσ.1],by nlinarith [ht'.2,mul_le_mul_of_nonneg_left hσ.2 hv.le]⟩
    let a := max r (scRho N)
    let B := B₀/a^2
    have ha : 0<a := hr.trans_le (le_max_left _ _)
    have hB : 0≤B := by positivity
    have hKb' (j : ℕ) (hj : j≤3) (x : Pos) : ‖iteratedFDeriv ℝ j K x‖≤B*(r^j)⁻¹ := by
      have hjB : Bs j≤B₀ := by
        interval_cases j
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      refine (hKb j hj x).trans ?_
      calc
        _ ≤ B₀*(r^j*a^2)⁻¹ := mul_le_mul_of_nonneg_right hjB (by positivity)
        _ = _ := by unfold B; field_simp
    have hq : 0≤charge N := by unfold charge; positivity
    have hp := piece_integral_jets hE ht' hτ hτpad hsm hh.le hhv hv₀ hv₀v hv hvτ hr he he1 hvr
      K hK hKodd B L (charge N) hB hL hq hKb' hSupp z z'
      (hpath hE.data hE.flow hv (hvτ.trans hτ1) hh.le hhv htW hwin z z')
    refine ⟨hp.1,?_⟩
    intro n hj s hs
    refine (hp.2 n hj s hs).trans ?_
    let I := τ*r^2+r⁻¹*∫ u in v₀..v,
      if ‖(ref E.φ t u z).1-(ref E.φ t u z').1‖≤12*r then
        ell+min 1 (r+‖(ref E.φ t u z).2-(ref E.φ t u z').2‖) else 0
    have hI : 0≤I := by
      apply add_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hr.le) _)
      rw [intervalIntegral.integral_of_le hv₀v]
      apply integral_nonneg
      intro u
      dsimp only
      split <;> positivity
    change A*(charge N*r*B)*(ell^n)⁻¹*I≤(A*B₀+1)*(charge N*r/a^2*(ell^n)⁻¹*I)
    have heq : A*(charge N*r*B)*(ell^n)⁻¹*I=A*B₀*(charge N*r/a^2*(ell^n)⁻¹*I) := by unfold B; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact ⟨1,one_pos,0,fun E hE=>False.elim (hgood ⟨hE.data.pad_pos,hE.data.C_pos,hE.data.c_pos⟩)⟩

end ChaosF.Proofs
