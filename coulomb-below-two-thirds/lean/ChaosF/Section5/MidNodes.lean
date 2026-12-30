module

public import ChaosF.Section5.Proofs.MidLinearExchangeRoot
public import ChaosF.Section5.Proofs.MidEndpointRoot
public import ChaosF.Section4.Proofs.ContactListFinal
public import ChaosF.Section5.Proofs.MidPieceEndpointRoot
public import ChaosF.Section5.Proofs.MidLinearRoot
public import ChaosF.Section5.Proofs.CentralCubeRoot
public import ChaosF.Section5.Proofs.CentralDefectRoot
public import ChaosF.Section5.Proofs.CentralShell
public import ChaosF.Section5.Proofs.NoncentralShell
public import ChaosF.Section5.Proofs.CentralEdges
public import ChaosF.Section5.Proofs.BallVisits
public import ChaosF.Section5.Proofs.BackTransfer
public import ChaosF.Section5.Proofs.LightRows
public import ChaosF.Section5.Proofs.CoefClass
public import ChaosF.Section5.Proofs.WeightedError
public import ChaosF.Section5.Proofs.FutureVisitError
public import ChaosF.Section4.PointwiseNodes
public import ChaosF.Section4.StepNodes
public import ChaosF.Section5.Proofs.MidTransport
public import ChaosF.Section5.Proofs.VisitRows
public import ChaosF.Section5.Proofs.CanonLists
public import ChaosF.Section5.Proofs.CanonRows
public import ChaosF.Section5.Proofs.AvgSums
public import ChaosF.Section5.Proofs.VisitWeightMain
public import ChaosF.Section5.Proofs.VisitTime
public import ChaosF.Section5.Proofs.PieceDerivativeParameters
public import ChaosF.Section5.Proofs.MidSplitParameters
public import ChaosF.Section5.MidDefs
public import ChaosF.Section5.Proofs.CoefLists

/-! # Part F, Section 5: the nodes of `mid_step` (L4190-5331)

Order: `visit_time`, `mid_split`, `piece_derivatives` (deterministic); `avg_sums`, `canon_lists`, `mid_transport` (the averaged sums); `visit_rows`, `future_visit_error` (`w:lemma`), `weighted_error`
(`w:all`); `coef_lists`, `light_rows`, `ball_visits`, `linear_positive_test`, `linear_exchange` (first variation); `noncentral_shell`; `central_tests`, `backward_transfer`, `central_shell`; `piece_endpoint`,
`mid_endpoint` (`I:end`) and then `mid_step` in `Section4/Frame.lean`.
A test at the end `b` of a step is an event for the product law at `b`: for the array `y` it is transported from `a`.
Lists: `C, m` are chosen before `C', m'` (the allowance of the sublists), then `c, N₀`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S5

/-! ## Deterministic preliminaries -/

/-- **`I:visit`** (L4227-4238). -/
theorem visit_time (T pad Cf cf A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ r : ℝ, 0 < r → r ≤ 2 * scTau N → ∀ z z' : Phase,
      ∫ u in (0 : ℝ)..scTau N, (if ‖(E.φ (t + u) t z).1 - (E.φ (t + u) t z').1‖ ≤ A * r then min 1 (r + ‖(E.φ (t + u) t z).2 - (E.φ (t + u) t z').2‖) else 0) ≤ C * r :=
  ChaosF.Proofs.visit_time_proof T pad Cf cf A hA

set_option backward.isDefEq.respectTransparency false in
/-- **Decomposition into pieces** (L4318-4330): `O(L²)` pieces, up to the ball at `N^{-5}`. -/
theorem mid_split (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ (Bs' : ℕ → ℝ) (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt →
      ∃ (n : ℕ) (Qs : Fin n → Piece), (n : ℝ) ≤ C * logScale N ^ 2 ∧ (∀ l, (Qs l).Ok N Bs') ∧ ∀ t ∈ Icc 0 T, ∀ z z' : Phase,
        |primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t z z' - ∑ l, (Qs l).P E N t z z'| ≤ (N : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨Bs',N₀,h⟩ := ChaosF.Proofs.mid_split_parameters χ hχ Bs T pad Cf cf
  refine ⟨Bs',78,N₀,by norm_num,?_⟩
  intro E hE hT N hN h2 Kt hKt
  obtain ⟨J,L,hcount,hShell,hLag,hError⟩ := h E hE hT N hN h2 Kt hKt.smooth hKt.radial hKt.bounds
  let n := J*(L+1)
  let e : Fin J × Fin (L+1) ≃ Fin n := finProdFinEquiv
  let Qs : Fin n → Piece := fun l=>
    { K := shellK χ Kt (scTau N/(2:ℝ)^(e.symm l).1.val)
      r := scTau N/(2:ℝ)^(e.symm l).1.val
      v₀ := ChaosF.Proofs.midLagEnd (scH N) (scTau N) (e.symm l).2.val
      v := ChaosF.Proofs.midLagEnd (scH N) (scTau N) ((e.symm l).2.val+1) }
  refine ⟨n,Qs,?_,?_,?_⟩
  · simpa [n,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hcount
  · intro l
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hShell (e.symm l).1.val (e.symm l).1.isLt
    exact ⟨⟨hc,hd,he,hf⟩,ha,hb,hLag (e.symm l).2.val (e.symm l).2.isLt⟩
  · intro t ht z z'
    have heq : (∑ l, (Qs l).P E N t z z') =
      ∑ j ∈ Finset.range J,∑ i ∈ Finset.range (L+1),charge N*
        ∫ u in ChaosF.Proofs.midLagEnd (scH N) (scTau N) i..ChaosF.Proofs.midLagEnd (scH N) (scTau N) (i+1),
          (1-u/scTau N)*centredS E.s E.f (shellK χ Kt (scTau N/(2:ℝ)^j)) (t+u)
            (E.φ (t+u) t z) (E.φ (t+u) t z') := by
      rw [← Equiv.sum_comp e (fun l=> (Qs l).P E N t z z')]
      simp only [Qs,Equiv.symm_apply_apply,Piece.P]
      rw [Fintype.sum_prod_type]
      let f := fun (j i : ℕ)=>charge N*
        ∫ u in ChaosF.Proofs.midLagEnd (scH N) (scTau N) i..ChaosF.Proofs.midLagEnd (scH N) (scTau N) (i+1),
          (1-u/scTau N)*centredS E.s E.f (shellK χ Kt (scTau N/(2:ℝ)^j)) (t+u)
            (E.φ (t+u) t z) (E.φ (t+u) t z')
      change (∑ j : Fin J,∑ i : Fin (L+1),f j.val i.val) = ∑ j ∈ Finset.range J,∑ i ∈ Finset.range (L+1),f j i
      calc
        _ = ∑ j : Fin J,∑ i ∈ Finset.range (L+1),f j.val i :=
          Finset.sum_congr rfl fun j _=>Fin.sum_univ_eq_sum_range (f j.val) (L+1)
        _ = _ := Fin.sum_univ_eq_sum_range (fun j=>∑ i ∈ Finset.range (L+1),f j i) J
    rw [heq]
    exact hError t ht z z'

set_option backward.isDefEq.respectTransparency false in
/-- **`I:der`** (L4333-4361): derivatives of a piece up to order three, on scaled increments at most `2ℓ`; size, mean and centring. -/
theorem piece_derivatives (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → ∀ t ∈ Icc 0 T,
      Measurable (Function.uncurry (Q.P E N t)) ∧ (∀ z z', Q.P E N t z z' = Q.P E N t z' z) ∧ (∀ z, ∫ z', Q.P E N t z z' ∂(markLaw E.f t) = 0) ∧
      ∀ z z' : Phase, ContDiff ℝ 3 (Q.F E N t z z') ∧
        (∀ n ≤ 3, ∀ s : Phase × Phase, ‖s‖ ≤ 2 * Q.ell → ‖iteratedFDeriv ℝ n (Q.F E N t z z') s‖ ≤ C * (Q.U N * (Q.ell ^ n)⁻¹ * Q.I E N A t z z')) := by
  obtain ⟨N₁,hc⟩ := ChaosF.Proofs.piece_centring_proof T pad Cf cf
  obtain ⟨C,hC,N₂,hv⟩ := ChaosF.Proofs.piece_derivative_parameters Bs T pad Cf cf
  refine ⟨12,C,by norm_num,hC,max N₁ N₂,?_⟩
  intro E hE hT N hN h2 Q hQ t ht
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr := (Real.rpow_pos_of_pos hn (-5:ℝ)).trans_le hQ.low
  obtain ⟨hv₀,hv₀v,hvp,hvτ⟩ := ChaosF.Proofs.visit_lag_params N h2 Q.v₀ Q.v hQ.lag
  have hKc := hQ.shell.smooth.continuous
  have hKodd (x : Pos) : Q.K (-x) = -Q.K x := by
    obtain ⟨g,hg⟩ := hQ.shell.radial
    rw [hg (-x),hg x,norm_neg,smul_neg]
  have hKb (x : Pos) : ‖Q.K x‖ ≤ Bs 0*((max Q.r (scRho N))^2)⁻¹ := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using hQ.shell.bounds 0 x
  have hM : ∃ M : ℝ, 0≤M ∧ ∀ x, ‖Q.K x‖≤M := by
    refine ⟨max 0 (Bs 0)*((max Q.r (scRho N))^2)⁻¹,by positivity,fun x=>(hKb x).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hp := hc E hE hT N (by omega) h2 Q.K hKc hKodd hM t ht Q.v₀ Q.v hv₀ hv₀v hvτ
  have hP : (fun z z' : Phase => charge N*∫ u in Q.v₀..Q.v,
    (1-u/scTau N)*centredS E.s E.f Q.K (t+u) (E.φ (t+u) t z) (E.φ (t+u) t z')) = Q.P E N t := by
    funext z z'; rfl
  rw [hP] at hp
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  intro z z'
  have hval := hv E hE hT N (by omega) h2 t ht Q.r Q.v₀ Q.v hr hQ.lag
    Q.K (hQ.shell.smooth.of_le (by simp)) hKodd (fun j _ x=>hQ.shell.bounds j x) hQ.shell.support z z'
  have hm : Q.m N/N = scTau N*Q.r^2 := by unfold Piece.m; field_simp
  unfold Piece.F Piece.U Piece.ar Piece.I Piece.ell
  rw [hm]
  simpa only [Piece.P_eq_vel,ChaosF.S3.ref,bracket,mul_assoc] using hval

/-- Size and mean of the visit weight (L4346-4348), for each `A`. -/
theorem visit_weight (T pad Cf cf A : ℝ) (hA : 1 ≤ A) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → ∀ t ∈ Icc 0 T,
      Measurable (Function.uncurry (Q.I E N A t)) ∧ ∀ z, (∀ z', 0 ≤ Q.I E N A t z z' ∧ Q.I E N A t z z' ≤ C) ∧ ∫ z', Q.I E N A t z z' ∂(markLaw E.f t) ≤ C * (Q.m N / N) := by
  obtain ⟨C,hC,N₀,h⟩ := ChaosF.Proofs.visit_weight_parameters T pad Cf cf A hA
  refine ⟨C,hC,N₀,?_⟩
  intro E hE hT N hN h2 Q hQ t ht
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr := (Real.rpow_pos_of_pos hn (-5:ℝ)).trans_le hQ.low
  obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := ChaosF.Proofs.visit_lag_params N h2 Q.v₀ Q.v hQ.lag
  have hp := h E hE hT N hN h2 t ht Q.r Q.v₀ Q.v hr hQ.high hv₀ hv₀v hv hvτ
  have hm : Q.m N / N = scTau N*Q.r^2 := by unfold Piece.m; field_simp
  have he : Q.I E N A t = fun z z' =>
      scTau N*Q.r^2+Q.r⁻¹*∫ u in Q.v₀..Q.v,
        if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖ ≤ A*Q.r then
          min 1 (Q.r/Q.v)+min 1 (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t z').2‖) else 0 := by
    funext z z'
    simp only [Piece.I,Piece.ell,hm]
  rw [he,hm]
  exact hp

/-! ## The averaged sums at a fixed time -/

/-- **`I:avgsum`** (L4240-4257), with the stronger bound `≪ p τ` for the sum of `P_t` (L4289-4291). -/
theorem avg_sums (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ Z ∈ G,
        |pairSum Finset.univ (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t) Z| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) ∧
        |pairSum Finset.univ (primitiveBS E.s E.f E.φ (midK χ Kt N) N (scTau N) t) Z| ≤ (N : ℝ) ^ (-c) * likelihoodScale N :=
  ChaosF.Proofs.avg_sums_proof χ hχ Bs T pad Cf cf a ha

/-- **The rows of the averaged kernels** (L4259-4284): absolute rows of the part below `R₁` towards a list `Dᶜ`, signed rows of the part above `R₁` on any list missing `O_L(p_+)` labels. -/
theorem canon_rows (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∀ t ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ Z ∈ G,
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          ∀ prim ∈ ({fun K => primitivePS E.s E.f E.φ K N (scTau N) t, fun K z z' => scTau N * primitiveBS E.s E.f E.φ K N (scTau N) t z z'} : Set ((Pos → Pos) → Phase → Phase → ℝ)),
            (∀ i, ∑ j ∈ Dᶜ.erase i, |prim (radialForce χ (midK χ Kt N) (R1 N)) (Z i) (Z j)| ≤ (N : ℝ) ^ (-c) * (scH N / muPlus (scH N) N)) ∧
            (∀ i j, |prim (radialForce χ (midK χ Kt N) (R1 N)) (Z i) (Z j)| ≤ C * (charge N / scRho N)) ∧
            ∀ S' : Finset (Fin N), (S'ᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N → ∀ i,
              |∑ j ∈ S'.erase i, prim (fun x => midK χ Kt N x - radialForce χ (midK χ Kt N) (R1 N) x) (Z i) (Z j)| ≤ (N : ℝ) ^ (-c) * (scH N / muPlus (scH N) N) :=
  ChaosF.Proofs.canon_rows_proof χ hχ Bs T pad Cf cf a ha

/-- **The canonical lists** (L4284-4306): the choice of `S_t` depends on the configuration at `t` only. -/
theorem canon_lists (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∃ canon : ℝ → Config N → Finset (Fin N), ∀ t ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ Z ∈ G,
          let P := primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t
          let B := primitiveBS E.s E.f E.φ (midK χ Kt N) N (scTau N) t
          (((canon t Z)ᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N) ∧ |pairSum (canon t Z) P Z| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) ∧
          (∀ S' ⊆ canon t Z, (S'ᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N → |pairSum S' P Z - pairSum (canon t Z) P Z| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)) ∧
          ∀ S' : Finset (Fin N), (S'ᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N → |pairSum S' B Z| ≤ (N : ℝ) ^ (-c) * likelihoodScale N :=
  ChaosF.Proofs.canon_lists_proof χ hχ Bs T pad Cf cf a ha

/-- **The transport identity on a step** (L4218-4224): along the reference array from the start of the step. -/
theorem mid_transport (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∀ I : Step N, I.InTime T →
      ∀ (Z : ℝ → Config N) (S : Finset (Fin N)),
        I.work E (midK χ Kt N) S (I.ref E Z false) = pairSum S (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.a) (Z I.a) -
          pairSum S (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b) (fin I E Z false) +
          ∫ u in I.a..I.b, pairSum S (primitiveBS E.s E.f E.φ (midK χ Kt N) N (scTau N) u) (I.ref E Z false u) :=
  mid_transport_proof χ hχ Bs T pad Cf cf

/-! ## The step error on pairs with a future visit -/

/-- **`I:gram`** (L4362-4377 of the shells): the visit rows and the Gram rows of `|G|` and of the weight on a list. -/
theorem visit_rows (Bs : ℕ → ℝ) (T pad Cf cf a A : ℝ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ w ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        (∀ i, ∑ j ∈ Dᶜ.erase i, Q.I E N A t (w i) (w j) ≤ C * logScale N ^ m * (1 + Q.m N)) ∧
        (∀ i ∈ Dᶜ, ∑ j ∈ Dᶜ, N * ∫ z, ‖Q.G E N t (w i) z‖ * ‖Q.G E N t (w j) z‖ ∂(markLaw E.f t) ≤ C * logScale N ^ m * (charge N / scRho N ^ 2 * scTau N ^ 3 + scTau N ^ 4)) ∧
        ∀ i ∈ Dᶜ, ∑ j ∈ Dᶜ, N * ∫ z, Q.I E N A t (w i) z * Q.I E N A t (w j) z ∂(markLaw E.f t) ≤ C * logScale N ^ m * (Q.m N + Q.m N ^ 2) :=
  visit_rows_proof Bs T pad Cf cf a A ha hA

/-- `B_* = q/d³`, `a₁ = h + a₀ + h B_*(h + d_s)`, `A_* = 1 + N h² a₁` on inner steps. -/
noncomputable def bStar (N : ℕ) : ℝ := charge N / scd N ^ 3
noncomputable def aStar (N : ℕ) : ℝ := 1 + N * scH N ^ 2 * (scH N + a0 (scd N) N + scH N * bStar N * (scH N + scds N))

/-- **Lemma `w:lemma`** (L4366-4515): `w:gain`. -/
theorem future_visit_error (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a A : ℝ) (ha : 0 < a) (hA : 1 ≤ A) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → Q.m N ≤ 1 → Q.r ≤ scH N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧ ∀ back,
          ∑ i ∈ S₁, ∑ j ∈ S₁.erase i, Q.I E N A I.b (fin I E Z back i) (fin I E Z back j) * I.err E Z back i ≤
            C * logScale N ^ m * (scH N * (CPlus (E.ε N) (scH N) (scd N) N + aStar N) * Q.m N + aStar N * Q.r +
              scH N ^ 2 * bStar N * (scd N / scH N) * Real.sqrt (N * Q.m N * scH N) + scH N * likelihoodScale N * (charge N / scd N ^ 2 + scH N)) :=
  ChaosF.Proofs.future_visit_error_proof χ Bs T pad Cf cf a A ha hA r Cl ml m₁
    (S4.pointwise_difference χ hχ T pad Cf cf (a + 2) (by linarith) r hr Cl ml m₁)
    (S4.force_difference_sum χ hχ T pad Cf cf (a + 2) (by linarith) r hr Cl ml m₁)

/-- **`w:all`** (L4517-4531). -/
theorem weighted_error (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a A : ℝ) (ha : 0 < a) (hA : 1 ≤ A) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧ ∀ back,
          ∑ i ∈ S₁, ∑ j ∈ S₁.erase i, Q.U N / Q.ell * Q.I E N A I.b (fin I E Z back i) (fin I E Z back j) * I.err E Z back i ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.weighted_error_proof χ Bs T pad Cf cf a A ha hA r Cl ml m₁
    (future_visit_error χ hχ Bs T pad Cf cf a A ha hA r hr Cl ml m₁)
    (S4.force_difference_sum χ hχ T pad Cf cf (a+1) (by linarith) r hr Cl ml m₁)

/-! ## The first variation with truncated impulses: tests for the product law at `b` -/

/-- **Large impulses and clipped coefficients** (L4619-4650, `central:large`; L4785-4832, `I:coeff`) on a list `Dᶜ`: speeds, degrees with all sources, individual cap, square sums; rows and squares of
`c_i^I` for a prescribed class `I = J` of sources and a truncation `g`. -/
theorem coef_lists (T pad Cf cf a CM : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G,
        let A := coefA I E back M w
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          (∀ i ∈ Dᶜ, ‖(w i).2‖ ≤ logScale N ^ 2) ∧
          (∀ i ∈ Dᶜ, ((Finset.univ.filter fun k => tStar N < ‖A i k‖ ∨ tStar N < ‖A k i‖).card : ℝ) ≤ C * logScale N ^ m) ∧
          (∀ i ∈ Dᶜ, ∀ k, ‖A i k‖ ≤ Real.sqrt (scH N / likelihoodScale N)) ∧
          (∀ i ∈ Dᶜ, ∀ k, tStar N < ‖A i k‖ → ‖(w i).1 - (w k).1‖ ≤ C * logScale N ^ m * scH N) ∧
          ∑ i ∈ Dᶜ, ∑ k ∈ (Finset.univ.erase i).filter (fun k => tStar N < ‖A i k‖), ‖A i k‖ ^ 2 ≤ C * logScale N ^ m * scH N :=
  ChaosF.Proofs.coef_lists_proof T pad Cf cf a CM ha

/-- **`I:coeff`** for a prescribed class `J` of sources (L4766-4832). -/
theorem coef_class (T pad Cf cf a CM : ℝ) (ha : 0 < a) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ J : Finset (Fin N), ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G,
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          ∀ ell ∈ Ioc (0 : ℝ) 1, ∀ g : Phase → Phase × ℝ, IsClip ell (tStar N) g → let ci := fun i => ∑ k ∈ J.erase i, g (coefA I E back M w i k)
            (∀ i ∈ Dᶜ, ‖ci i‖ ≤ C * logScale N ^ m * min (ell + tStar N + eStar N) (Real.sqrt (scH N / likelihoodScale N) + tStar N + eStar N)) ∧
            ∑ i ∈ Dᶜ, ‖ci i‖ ^ 2 ≤ C * logScale N ^ m * scH N :=
  ChaosF.Proofs.coef_class_proof T pad Cf cf a CM ha Bs

/-- **`central:light`** (L4652-4766): the full rows of the small impulses, outside `O_L(p)` balls of radius `O_L(h)`, are controlled by `O_L(1)` families of balls with few members. -/
theorem light_rows (T pad Cf cf a CM : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let Λ := C * logScale N ^ m
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ Λ * likelihoodScale N ∧
        ∃ Cs₀ : Finset Pos, (Cs₀ : Set Pos) ⊆ posGrid N ∧ (Cs₀.card : ℝ) ≤ Λ * likelihoodScale N ∧
        ∃ (n : ℕ) (y Bv : Fin n → ℝ) (Cs : Fin n → Finset Pos), (n : ℝ) ≤ Λ ∧
          (∀ l, y l ∈ Icc (scH N) 1 ∧ (∃ k : ℕ, y l = 2⁻¹ ^ k) ∧ aTh N ≤ Bv l ∧ Bv l ≤ Λ * bStar' N ∧ (Cs l : Set Pos) ⊆ posGrid N ∧
            ((Cs l).card : ℝ) ≤ Λ * (likelihoodScale N / (N * y l * Bv l ^ 2) + likelihoodScale N / (N * y l ^ 2 * Bv l))) ∧
          ∀ i ∈ Dᶜ, ¬ InBalls (Λ * scH N) Cs₀ (w i).1 →
            ‖∑ k ∈ (Finset.univ.erase i).filter (fun k => ‖coefA I E back M w i k‖ ≤ tStar N), coefA I E back M w i k‖ ≤
              Λ * (tStar N + ∑ l, if InBalls (Λ * y l) (Cs l) (w i).1 then scH N * Bv l else 0) :=
  ChaosF.Proofs.light_rows_proof T pad Cf cf a CM ha

/-- **Visits from prescribed balls** (L4744-4766, and the unions in `central:cubes`): for all families of at most `C' L^{m'} p` grid balls of radius `y` simultaneously, the visit weight from (or to) the
marks in the balls, without and with the edges of the other mark. -/
theorem ball_visits (Bs : ℕ → ℝ) (T pad Cf cf a A CM C' : ℝ) (m' : ℕ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → Q.r ≤ rc N → ∀ y ∈ Icc (scH N) (logScale N ^ m'),
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let Λ := C * logScale N ^ m
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ Λ * likelihoodScale N ∧ ∀ Cs : Finset Pos, (Cs : Set Pos) ⊆ posGrid N → (Cs.card : ℝ) ≤ C' * logScale N ^ m' * likelihoodScale N →
            ((Finset.univ.filter fun i => InBalls y Cs (w i).1).card : ℝ) ≤ Λ * (likelihoodScale N + N * (Cs.card * y ^ 3)) ∧
            (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, if InBalls y Cs (w i).1 then Q.I E N A I.b (w i) (w j) else 0) ≤ Λ * (likelihoodScale N * (1 + Q.m N) + N * (Cs.card * y ^ 3) * Q.m N) ∧
            (Q.Central N → ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, (if InBalls y Cs (w i).1 ∨ InBalls y Cs (w j).1 then
                Q.I E N A I.b (w i) (w j) * ∑ k ∈ (edges (coefA I E back M w) (Q.tc N) i).erase j, edgeD (coefA I E back M w) Q.ell i k else 0) ≤
              Λ * (likelihoodScale N * (1 + Q.m N) + N * (Cs.card * y ^ 3) * Q.m N * (charge N * scH N / Q.ell ^ 2))) :=
  ChaosF.Proofs.ball_visits_proof Bs T pad Cf cf a A CM C' m' ha hA

/-- **`central:linear` and `central:positive`** (L4834-4926), on lists missing `O_L(p)` labels; and the repeated-source sum `central:diag` on the list. -/
theorem linear_positive_test (Bs : ℕ → ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → ∀ g : Phase → Phase × ℝ, IsClip Q.ell (tStar N) g →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let ci := coefC g (coefA I E back M w)
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, Q.U N * Q.I E N A I.b (w i) (w j) * F0 (‖ci i‖ / Q.ell) ≤
              C * logScale N ^ m * (scH N * scTau N ^ 3 * Q.r / Q.ar N ^ 2) + (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)) ∧
            (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, Q.U N / Q.ell * Q.I E N A I.b (w i) (w j) * min Q.ell ‖coefA I E back M w i j‖ ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)) ∧
            ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * likelihoodScale N →
              |∑ i ∈ S, ∑ j ∈ S.erase i, Q.G E N I.b (w i) (w j) (ci i).1| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.linear_positive_test_proof Bs T pad Cf cf a A CM ha hA

/-- **Extension to `O_L(p_+)` omissions** (L4928-4972). -/
theorem linear_exchange (Bs : ℕ → ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → ∀ g : Phase → Phase × ℝ, IsClip Q.ell (tStar N) g →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let ci := coefC g (coefA I E back M w)
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N →
              |∑ i ∈ S, ∑ j ∈ S.erase i, Q.G E N I.b (w i) (w j) (ci i).1| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.linear_exchange_proof Bs T pad Cf cf a A CM ha hA

/-! ## The non-central shells -/

/-- **The non-central shells** (L4974-5005), a deterministic lemma: Taylor's formula at `y` on pairs with small increments, the positive bounds at both ends on the others.  `ey, ez` are the errors of the first
variation at the two ends. -/
theorem noncentral_shell (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (A : ℝ) (hA : 1 ≤ A) (CD : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → ∀ t ∈ Icc 0 T,
      (∀ z z' : Phase, ContDiff ℝ 3 (Q.F E N t z z') ∧ ∀ n ≤ 3, ∀ s : Phase × Phase, ‖s‖ ≤ 2 * Q.ell →
        ‖iteratedFDeriv ℝ n (Q.F E N t z z') s‖ ≤ CD * (Q.U N * (Q.ell ^ n)⁻¹ * Q.I E N A t z z')) →
      ∀ (y z : Config N) (e : Fin N → Phase) (ay az : Fin N → Fin N → Phase) (ey ez : Fin N → ℝ) (S : Finset (Fin N)) (δ : ℝ),
        (∀ i, z i = y i + bracket (scH N) (e i)) → (∀ i ∈ S, ‖e i - ∑ k ∈ Finset.univ.erase i, ay i k‖ ≤ ey i) →
        (∀ i ∈ S, 0 ≤ ez i) → (∀ i ∈ S, ‖e i‖ ≤ CD * (‖∑ k ∈ Finset.univ.erase i, az i k‖ + ez i)) →
        (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N / Q.ell * Q.I E N A t (y i) (y j) * ey i ≤ δ) → (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N / Q.ell * Q.I E N A t (z i) (z j) * ez i ≤ δ) →
        NoncentralTests Q E A t y ay S δ →
        (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N * Q.I E N A t (z i) (z j) * F0 (‖coefC (clipN Q.ell (tStar N)) az i‖ / Q.ell) ≤ δ) →
          |pairSum S (Q.P E N t) z - pairSum S (Q.P E N t) y| ≤ C * δ :=
  ChaosF.Proofs.noncentral_shell_proof Bs T pad Cf cf A hA CD

/-! ## The central shells -/

/-- **`central:row`, `central:rare`** (L5021-5110): the coincidences of edges on a list. -/
theorem central_edges (Bs : ℕ → ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → Q.Central N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let a' := coefA I E back M w
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            (∀ i ∈ Dᶜ, ((edges a' (Q.tc N) i).card : ℝ) ≤ C * logScale N ^ m) ∧
            (∑ i ∈ Dᶜ, rowD a' Q.ell (Q.tc N) i ≤ C * logScale N ^ m * (scH N / Q.ell ^ 2 + likelihoodScale N)) ∧
            ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, Q.U N * Q.I E N A I.b (w i) (w j) * (rowD a' Q.ell (Q.tc N) i * (Q.kap N + rowZ a' Q.ell (Q.tc N) j) + rowB a' Q.ell (Q.tc N) i) ≤
              (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.central_edges_proof Bs T pad Cf cf a A CM ha hA

/-- **`central:cubes`** (L5112-5178) and the pairs meeting the exceptional set (L5238-5250), on a list. -/
theorem central_cubes (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → Q.Central N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let a' := coefA I E back M w
          ∃ D 𝒜 : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            (∑ i ∈ Dᶜ \ 𝒜, ∑ j ∈ (Dᶜ \ 𝒜).erase i, Q.U N * Q.I E N A I.b (w i) (w j) * (F1 (rowU a' Q.ell (Q.tc N) i) +
              rowD a' Q.ell (Q.tc N) i * (min 1 (rowU a' Q.ell (Q.tc N) i) + min 1 (rowU a' Q.ell (Q.tc N) j))) ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)) ∧
            ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, (if i ∈ 𝒜 ∨ j ∈ 𝒜 then Q.U N * Q.I E N A I.b (w i) (w j) * (1 + rowZ a' Q.ell (Q.tc N) i + rowZ a' Q.ell (Q.tc N) j +
              (‖coefC (clipPhi χ Q.ell) a' i‖ + ‖coefC (clipPhi χ Q.ell) a' j‖) / Q.ell) else 0) ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  apply Proofs.central_cubes_from_positive χ hχ Bs T pad Cf cf a A CM ha hA
  obtain ⟨Cp,hCp,mp,hp⟩ := linear_positive_test Bs T pad Cf cf (a+4) A CM (by positivity) hA
  obtain ⟨dp,hdp,Np,hp'⟩ := hp 1 0
  refine ⟨Cp,hCp,mp,dp,hdp,Np,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ g hg
  obtain ⟨G,hG,hGw⟩ := hp' E hE hET N hNN hN I hI ht back M hM Q hQ g hg
  refine ⟨G,hG,?_⟩
  intro w hw
  obtain ⟨D,hD,hpos,hdiag,_⟩ := hGw w hw
  exact ⟨D,hD,hpos,hdiag⟩

/-- **`central:theta`, `central:defect`** (L5180-5236), on lists missing `O_L(p_+)` labels. -/
theorem central_defect (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a CM : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → Q.Central N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let a' := coefA I E back M w
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N →
            |∑ i ∈ S, ∑ j ∈ S.erase i, Q.P E N I.b (w i) (w j) * coefC (theta χ Q.ell) a' i| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) ∧
            |∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ edges a' (Q.tc N) i, trap χ Q.ell (Q.F E N I.b (w i) (w j)) (a' i k) 0| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.central_defect_proof χ hχ Bs T pad Cf cf a CM ha

/-- **Backward impulses as forward ones** (L4583-4590, L5010-5019): `S_h^{-1} DΦ S_h` is bounded and the forward displacement is, up to `C h³|e|²` and the backward error, the sum of the transformed backward impulses. -/
theorem backward_transfer (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → IsRecv C (recvBack I E) ∧
      ∀ Z : ℝ → Config N, (∀ i, fin I E Z true i = fin I E Z false i + bracket I.h (I.dev E Z false I.b i)) ∧
        ∀ i, ‖I.dev E Z false I.b i - ∑ k ∈ Finset.univ.erase i, coefA I E true (recvBack I E) (fin I E Z true) i k‖ ≤ C * (I.err E Z true i + I.h ^ 3 * ‖I.dev E Z false I.b i‖ ^ 2) ∧
          ‖I.dev E Z false I.b i‖ ≤ C * ‖I.dev E Z true I.a i‖ :=
  ChaosF.Proofs.backward_transfer_proof T pad Cf cf

/-- **The central shells** (L5252-5331), a deterministic lemma: the combination of the two ends of the displacement. -/
theorem central_shell (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (A : ℝ) (hA : 1 ≤ A) (CD : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs → Q.Central N → ∀ t ∈ Icc 0 T,
      (∀ z z' : Phase, ContDiff ℝ 3 (Q.F E N t z z') ∧ ∀ n ≤ 3, ∀ s : Phase × Phase, ‖s‖ ≤ 2 * Q.ell →
        ‖iteratedFDeriv ℝ n (Q.F E N t z z') s‖ ≤ CD * (Q.U N * (Q.ell ^ n)⁻¹ * Q.I E N A t z z')) →
      ∀ (y z : Config N) (e : Fin N → Phase) (ay az : Fin N → Fin N → Phase) (ey ez : Fin N → ℝ) (S 𝒜y 𝒜z : Finset (Fin N)) (Λ δ : ℝ), 1 ≤ Λ →
        (∀ i, z i = y i + bracket (scH N) (e i)) → (∀ i ∈ S, ‖e i - ∑ k ∈ Finset.univ.erase i, ay i k‖ ≤ ey i) → (∀ i ∈ S, ‖e i - ∑ k ∈ Finset.univ.erase i, az i k‖ ≤ ez i) →
        (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N / Q.ell * Q.I E N A t (y i) (y j) * ey i ≤ δ) → (∑ i ∈ S, ∑ j ∈ S.erase i, Q.U N / Q.ell * Q.I E N A t (z i) (z j) * ez i ≤ δ) →
        CentralTests χ Q E A t y ay 𝒜y S Λ δ → CentralTests χ Q E A t z az 𝒜z S Λ δ →
          |pairSum S (Q.P E N t) z - pairSum S (Q.P E N t) y| ≤ C * Λ ^ m * δ :=
  ChaosF.Proofs.central_shell_proof χ hχ Bs T pad Cf cf A hA CD

/-! ## The endpoint estimate -/

/-- The endpoint estimate for one piece: assembly of `noncentral_shell`, `central_shell` and the tests at both ends. -/
theorem piece_endpoint (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |pairSum S' (Q.P E N I.b) (Z I.b) - pairSum S' (Q.P E N I.b) (fin I E Z false)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  Proofs.piece_endpoint_proof χ hχ Bs T pad Cf cf a ha r hr Cl ml m₁ (fun a A ha hA => weighted_error χ hχ Bs T pad Cf cf a A ha hA r hr Cl ml m₁) (fun T pad Cf cf a ha r hr => Proofs.contact_lists_proof T pad Cf cf a ha r hr Work.signed_scalar_unif)

/-- **`I:end`** (L4308-4316): the sum over the pieces, and the ball at `N^{-5}`. -/
theorem mid_endpoint (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt →
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
          ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₁ S ∧ ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₁ S' →
            |pairSum S' (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b) (Z I.b) - pairSum S' (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) I.b) (fin I E Z false)| ≤
              (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  Proofs.mid_endpoint_proof χ hχ Bs T pad Cf cf a ha r hr mid_split piece_endpoint S4.inner_lists

end S5

end ChaosF
