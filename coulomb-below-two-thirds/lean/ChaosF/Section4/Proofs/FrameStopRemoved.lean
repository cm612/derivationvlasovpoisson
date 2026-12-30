module
public import ChaosF.Section4.Proofs.FrameStopDeterministic
public import ChaosF.Gen.EnvGood
public import RepulsiveChaos.Infra.Flow.Reference

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped Interval

/-- Exact interfaces of the two work nodes, kept as theorem inputs at
the assembly boundary (no import of the frozen Frame file). -/
def FrameNearWorkStatement : Prop :=
  ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (χ : ℝ → ℝ) (_hχ : RadialCutoff χ) (T pad Cf cf a : ℝ), 0 < a →
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => |∫ u in (0 : ℝ)..te, scoreSumS E.s E.f (nearK E χ N) u (Z u)| ≤ (N : ℝ) ^ (-c) * likelihoodScale N

def FrameOuterWorkStatement : Prop :=
  ∀ (χ : ℝ → ℝ) (_hχ : RadialCutoff χ) (T pad Cf cf : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw E.f 0 N {Z₀ | ∃ t ∈ Icc 0 (General.stopTime (E.K N) E.f T (B * likelihoodScale N) Z₀),
          (N : ℝ) ^ (-c) * likelihoodScale N + C * (∫ u in (0 : ℝ)..t, (likelihoodScale N + max 0 (likelihood E.ζ E.β E.f u Z₀))) <
            |∫ u in (0 : ℝ)..t, scoreSumS E.s E.f (fun x => E.K N x - nearK E χ N x) u (particleFlow E.ζ E.β u Z₀)|} ≤ ENNReal.ofReal (Real.exp (-c * likelihoodScale N))

set_option maxHeartbeats 650000 in
/-- Removal of the stop, conditional on exactly the two frozen work
nodes. The constants are selected in the order needed by the paper. -/
theorem frame_stop_removed_proof (hnear : FrameNearWorkStatement) (houter : FrameOuterWorkStatement)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf : ℝ) (hT : 0 < T) (hpad : 0 < pad) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw f 0 N (likelihoodBad ζ β T C f) ≤ ENNReal.ofReal (Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨χ,hχ⟩ := RepulsiveChaos.radialCutoff_exists
  obtain ⟨Cz,hCz,hZb⟩ := hζ.exists_bound
  let Cdata := max (envPotC T pad Cf cf) Cz
  obtain ⟨R,hR,hRate⟩ := rate_eq_scoreSum_proof ζ hζ T pad Cdata cf
  obtain ⟨C,hC,hOut⟩ := houter χ hχ T pad Cdata cf
  let A := 3+R*T
  let B := (A+1)*Real.exp (C*T)+1
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨co,hco,No,hNo⟩ := hOut B hB
  let a := B+3
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨cn,hcn,mt,Nn,hNn⟩ := hnear ζ hζ χ hχ T pad Cdata cf a ha
  obtain ⟨Np,hNp⟩ := tested_prob_proof pad Cdata cf B a hB (by dsimp [a]; linarith) mt
  let d := min co 1
  have hd : 0<d := lt_min hco one_pos
  obtain ⟨Ne,hNe⟩ := polynomial_paid_by_confidence 1 (d/2) (by positivity)
  let N₀ := No+Nn+Np+Ne+⌈64*Cdata⌉₊
  refine ⟨B,d/2,hB,by positivity, N₀,?_⟩
  intro f hf N hNN hN
  have hf' := frame_stop_data_mono hf (show Cf≤Cdata from (le_envPotC _ _ _ _).trans (le_max_left _ _))
  obtain ⟨φ,hφ,_⟩ := RepulsiveChaos.referenceFlow_exists_proof hf'.toRepulsive
  let E : Env := { f := f, φ := φ, ζ := ζ, β := β, T := T }
  have hE : E.Good pad Cdata cf := env_good_of_chaos hf (le_max_left _ _) hφ hζ hβ (hZb.mono (le_max_right _ _))
  have hCN : 64*Cdata≤(N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈64*Cdata⌉₊≤N by dsimp [N₀] at hNN; omega))
  let p := likelihoodScale N
  have hp : 0<p := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  let σ := General.stopTime (N:=N) (E.K N) f T (B*p)
  let BadN : Set (Config N) := {Z | ∃ te∈obsMesh T N,te≤σ Z ∧
    ¬ |∫ u in (0:ℝ)..te,scoreSum E.f (nearK E χ N) u (particleFlow ζ β u Z)|≤(N:ℝ)^(-cn)*p}
  let BadO : Set (Config N) := {Z | ∃ t∈Icc 0 (σ Z),
    (N:ℝ)^(-co)*p+C*(∫ u in (0:ℝ)..t,p+max 0 (likelihood ζ β f u Z))<
      |∫ u in (0:ℝ)..t,scoreSum E.f (fun x=>E.K N x-nearK E χ N x) u (particleFlow ζ β u Z)| }
  have hEs : ∀ (K : Pos → Pos) (t : ℝ) (W : Config N), scoreSumS E.s E.f K t W = scoreSum E.f K t W := fun _ _ _ => rfl
  have hQ := hNn E hE rfl rfl N (show Nn≤N by dsimp [N₀] at hNN; omega) hN
  simp only [hEs] at hQ
  have hbn : productLaw f 0 N BadN≤ENNReal.ofReal (Real.exp (-(a-B-1/2)*p)) :=
    hNp E hE N (show Np≤N by dsimp [N₀] at hNN; omega) hN _ hQ
  have hbo : productLaw f 0 N BadO≤ENNReal.ofReal (Real.exp (-co*p)) :=
    by
      have h := hNo E hE rfl N (show No≤N by dsimp [N₀] at hNN; omega) hN
      simp only [hEs] at h
      exact h
  have hsub : likelihoodBad (N:=N) ζ β T B f⊆BadN∪BadO := by
    intro Z hZ
    by_contra! hnot
    have hnn : Z∉BadN := fun hz=>hnot (Or.inl hz)
    have hno : Z∉BadO := fun hz=>hnot (Or.inr hz)
    have hm (s : ℝ) (hs : s∈obsMesh E.T N) (hs' : s≤σ Z) :
        |∫ u in (0:ℝ)..s,scoreSum E.f (nearK E χ N) u (General.flow (E.K N) u Z)|≤(N:ℝ)^(-cn)*p := by
      by_contra! hh
      exact hnn ⟨s,hs,hs',not_le.mpr hh⟩
    have ho (t : ℝ) (ht : t∈Icc 0 (σ Z)) :
        |∫ u in (0:ℝ)..t,scoreSum E.f (fun x=>E.K N x-nearK E χ N x) u (General.flow (E.K N) u Z)|≤
        (N:ℝ)^(-co)*p+C*(∫ u in (0:ℝ)..t,p+max 0 (General.likelihood (E.K N) E.f u Z)) := by
      by_contra! hh
      exact hno ⟨t,ht,hh⟩
    have hg := frame_stop_deterministic hE hf' hχ N hN hCN hC hR.le hcn hco Z
      (hRate β hβ f hf' N hN) hm ho
    obtain ⟨t,ht,hbad⟩ := hZ
    exact (not_lt_of_ge (hg t ht)) hbad
  have hdco : d≤co := min_le_left _ _
  have hda : d≤a-B-1/2 := by dsimp [a]; linarith [min_le_right co (1:ℝ)]
  have hpoly := hNe N (show Ne≤N by dsimp [N₀] at hNN; omega)
  have htwo : (2:ℝ)≤Real.exp (d/2*p) := (show (2:ℝ)≤(N:ℝ) by exact_mod_cast hN).trans (by simpa only [pow_one] using hpoly)
  calc _ ≤ productLaw f 0 N (BadN∪BadO) := measure_mono hsub
    _ ≤ productLaw f 0 N BadN+productLaw f 0 N BadO := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-d*p))+ENNReal.ofReal (Real.exp (-d*p)) := by
      apply add_le_add
      · exact hbn.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hda hp.le])))
      · exact hbo.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hdco hp.le])))
    _ = ENNReal.ofReal (2*Real.exp (-d*p)) := by rw [←ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
    _ ≤ ENNReal.ofReal (Real.exp (-(d/2)*p)) := ENNReal.ofReal_le_ofReal (calc
      _ ≤ Real.exp (d/2*p)*Real.exp (-d*p) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring)

end ChaosF.Proofs
