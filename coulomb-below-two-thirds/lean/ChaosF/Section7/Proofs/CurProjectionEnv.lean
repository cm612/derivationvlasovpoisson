module
public import ChaosF.Section7.Proofs.CurProjectionPaths
public import ChaosF.Section4.FrameDefs
public import ChaosF.Setting.Sanity
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical RepulsiveChaos
open scoped ENNReal

/-- Reuse the already proved soft-core continuity and cap estimates as
library inputs. No assumption on the frozen root is changed. -/
theorem cur_env_fine_facts {E : Env} {N : ℕ} {Bs : ℕ → ℝ} {Kt : Pos → Pos} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (hN : 2 ≤ N) (hsm : IsSmoothed Bs (E.K N) (scRho N) Kt)
    (hcore : ∀ ζ ε, Cutoff ζ → 0 < ε → Continuous (coreForce ζ ε) ∧
      ∀ x, ‖coreForce ζ ε x‖ ≤ 2/(max ε ‖x‖)^2) :
    let D := fineK E Kt N
    let B := 2+max 0 (Bs 0)
    let M := B/(E.ε N)^2
    Continuous D ∧ (∀ x, D (-x) = -D x) ∧ 0 ≤ M ∧ (∀ x, ‖D x‖ ≤ M) ∧
      (∀ x, scRho N ≤ ‖x‖ → D x=0) ∧ (∀ x, x≠0 → ‖D x‖ ≤ B/‖x‖^2) := by
  dsimp
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  have hp : 0 < scRho N := Real.rpow_pos_of_pos hn _
  have hrho : E.ε N ≤ scRho N := by
    unfold Env.ε coreRadius scRho powScale
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have hb : 7/10 ≤ E.β := hE.beta.1
    norm_num [eta]
    linarith
  obtain ⟨hc,hb⟩ := hcore E.ζ (E.ε N) hE.cut hε
  have hB : 0 ≤ 2+max 0 (Bs 0) := by positivity
  have hbound (x : Pos) : ‖fineK E Kt N x‖ ≤ (2+max 0 (Bs 0))/(max (E.ε N) ‖x‖)^2 := by
    have hsum : 0 < scRho N + ‖x‖ := by positivity
    have hmax : 0 < max (E.ε N) ‖x‖ := hε.trans_le (le_max_left _ _)
    have hle : max (E.ε N) ‖x‖ ≤ scRho N + ‖x‖ := max_le (by linarith [norm_nonneg x]) (by linarith)
    have hKt := hsm.bounds 0 x
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero,Real.rpow_neg hsum.le,Real.rpow_two] at hKt
    have hKt' : ‖Kt x‖ ≤ max 0 (Bs 0)/(max (E.ε N) ‖x‖)^2 := by
      calc
        _ ≤ Bs 0*((scRho N+‖x‖)^2)⁻¹ := hKt
        _ ≤ max 0 (Bs 0)*((scRho N+‖x‖)^2)⁻¹ := by gcongr; exact le_max_right _ _
        _ ≤ max 0 (Bs 0)*((max (E.ε N) ‖x‖)^2)⁻¹ := by gcongr
        _ = _ := by ring
    unfold fineK Env.K
    exact (norm_sub_le _ _).trans ((add_le_add (hb x) hKt').trans_eq (by ring))
  refine ⟨hc.sub hsm.smooth.continuous,?_,by positivity,?_,?_,?_⟩
  · intro x
    obtain ⟨g,hg⟩ := hsm.radial
    unfold fineK Env.K
    rw [coreForce_neg,hg (-x),hg x,norm_neg,smul_neg]
    abel
  · intro x
    exact (hbound x).trans (div_le_div_of_nonneg_left hB (by positivity)
      (pow_le_pow_left₀ hε.le (le_max_left _ _) _))
  · intro x hx
    unfold fineK Env.K
    rw [coreForce_eq_kernel hE.cut hε (hrho.trans hx), hsm.outside _ hx, sub_self]
  · intro x hx
    exact (hbound x).trans (div_le_div_of_nonneg_left hB (sq_pos_of_pos (norm_pos_iff.mpr hx))
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _))

/-- Concrete environment form of cur_projection; all hypotheses on the
step follow from Setup and Restart.Ok, with no velocity cutoff needed. -/
theorem cur_projection_env_proof (Bs : ℕ → ℝ) (pad Cf cf : ℝ)
    (hcore : ∀ ζ ε, Cutoff ζ → 0 < ε → Continuous (coreForce ζ ε) ∧
      ∀ x, ‖coreForce ζ ε x‖ ≤ 2/(max ε ‖x‖)^2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt →
      ∀ a b H : ℝ, 0 ≤ a → a ≤ b → b ≤ E.T → b-a ≤ H → ∀ Z : Config N, ∀ S : Finset (Fin N),
      |(∫ t in a..b,charge N*pairSum S (centredS E.s E.f (fineK E Kt N) t) (fun i=>E.φ t a (Z i))) -
        ∑ i∈S,∑ j∈S.filter (fun j=>i<j),charge N*∫ t in a..b,
          inner ℝ (fineK E Kt N ((E.φ t a (Z i)).1-(E.φ t a (Z j)).1))
            (E.s t (E.φ t a (Z i))-E.s t (E.φ t a (Z j)))| ≤
        (N:ℝ)^(-c)*(likelihoodScale N*H) := by
  let B := 2+max 0 (Bs 0)
  let D₀ := 2*Real.pi*B*(|Cf| * (∫ v : Pos, Real.exp (-(cf*‖v‖))))
  let W₀ := 16*Real.pi*(Cf*Cf*(∫ v : Pos, Real.exp (-(cf*‖v‖))))*B
  let A₀ := 3*(|Cf| *D₀ + W₀)
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀,B]; positivity
  have hBn : 0 ≤ B := by dsimp [B]; positivity
  have hI : 0 ≤ ∫ v : Pos, Real.exp (-(cf*‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hW₀ : 0 ≤ W₀ := mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_self_nonneg Cf) hI)) hBn
  have hA₀ : 0 ≤ A₀ := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (abs_nonneg _) hD₀) hW₀)
  obtain ⟨N₀,hN₀⟩ := cur_projection_scale A₀ hA₀
  refine ⟨1/20,by norm_num,N₀,?_⟩
  intro E hE N hN h2 Kt hsm a b H ha hab hb hH Z S
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let K := fineK E Kt N
  let R := scRho N
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  obtain ⟨hKc,hKodd,hM0,hM,hsupp,hdec⟩ := cur_env_fine_facts hE h2 hsm hcore
  let M := B/(E.ε N)^2
  change Continuous K at hKc
  change (∀ x, K (-x) = -K x) at hKodd
  change 0 ≤ M at hM0
  change (∀ x, ‖K x‖ ≤ M) at hM
  have hwin : Icc a b ⊆ paddedWindow E.T pad := by
    intro t ht
    exact ⟨by linarith [ha,ht.1,hE.data.pad_pos],by linarith [hb,ht.2,hE.data.pad_pos]⟩
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hh : 0 ≤ H := (sub_nonneg.mpr hab).trans hH
  have hInt := cur_projection_paths hE.data.toDensData hE.vel hE.flow hab hH hwin N Z S (charge N) hq K hKc hKodd M hM0 hM R B hR (by dsimp [B]; positivity) hsupp hdec
  exact hInt.trans (hN₀ N hN h2 H hh)

end ChaosF.Proofs
