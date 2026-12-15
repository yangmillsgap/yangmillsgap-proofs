import MassGap.Defs
import MassGap.Statement

open YangMills MassGap
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal NNReal Real

noncomputable section

private theorem matrix_fin1_pow (A : Matrix (Fin 1) (Fin 1) ℂ) (n : ℕ) :
    (A ^ n) 0 0 = (A 0 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

private def gTriv : GaugeGroup where
  n := 0
  image := ⊥
  imageClosed := by rw [Subgroup.coe_bot]; exact isClosed_singleton
  lieAlgebra := ⊥
  generates := by
    intro X
    constructor
    · intro hX
      have hX0 : X = 0 := by simpa using hX
      subst hX0
      intro t
      exact ⟨1, by simp⟩
    · intro h
      have hconstC : (fun t : ℝ => NormedSpace.exp (t • X 0 0)) = fun _ => (1 : ℂ) := by
        funext t
        obtain ⟨u, hu⟩ := h t
        have hu1 : (u.1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
          congrArg Subtype.val (Subgroup.mem_bot.mp u.2)
        have hexp1 : NormedSpace.exp (t • X) = 1 := hu.symm.trans hu1
        have hsumm0 : Summable fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • (t • X 0 0) ^ n := by
          have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • X 0 0)
          simpa [Rat.smul_def] using hs
        let g : ℕ → Fin 1 → Fin 1 → ℂ := fun n i j => (((Nat.factorial n : ℚ)⁻¹) • (t • X) ^ n) i j
        have hg : Summable g := by
          refine Pi.summable.mpr fun i => Pi.summable.mpr fun j => ?_
          rw [Fin.eq_zero i, Fin.eq_zero j]
          simpa [g, matrix_fin1_pow] using hsumm0
        have hsumm : Summable fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • (t • X) ^ n := hg
        have heval : (∑' n : ℕ, ((Nat.factorial n : ℚ)⁻¹) • (t • X) ^ n) 0 0 =
            ∑' n : ℕ, (((Nat.factorial n : ℚ)⁻¹) • (t • X) ^ n) 0 0 := by
          let ev : Matrix (Fin 1) (Fin 1) ℂ →+ ℂ :=
            { toFun := fun A => A 0 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
          have hev : Continuous ev :=
            (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
          exact (hsumm.hasSum.map ev hev).tsum_eq.symm
        have hval : (NormedSpace.exp (t • X)) 0 0 = NormedSpace.exp (t • X 0 0) := by
          rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
          dsimp only
          rw [heval]
          refine tsum_congr fun n => ?_
          simp [matrix_fin1_pow]
        have h1 : (NormedSpace.exp (t • X)) 0 0 = 1 := by simp [hexp1]
        exact hval.symm.trans h1
      have h0 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X 0 0)) 0 0 := by
        rw [hconstC]
        exact hasDerivAt_const (0 : ℝ) (1 : ℂ)
      have hX00 := hasDerivAt_exp_smul_const (X 0 0) (0 : ℝ)
      have hzero : X 0 0 = 0 := by simpa using hX00.unique h0
      have hX0 : X = 0 := by
        ext i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        exact hzero
      rw [hX0]
      exact Submodule.zero_mem _

private def CTriv : WilsonFamily gTriv where
  period p := ⟨p + 1, Nat.succ_pos p⟩
  denominator N := ⟨N + 1, Nat.succ_pos N⟩
  periodStrict := fun _ _ h => Nat.succ_lt_succ h
  denominatorStrict := fun _ _ h => Nat.succ_lt_succ h
  beta _ _ := 0
  haar := Measure.dirac 1
  probability := inferInstance
  invariantHaar :=
    { lt_top_of_isCompact := fun K _ => measure_lt_top _ K
      map_mul_left_eq_self := fun g => by
        have hg : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
        subst hg
        simp
      open_pos := fun U _ hne => by
        have hmem : (1 : gTriv.image) ∈ U := by
          obtain ⟨x, hx⟩ := hne
          have hx1 : x = 1 := Subtype.ext (Subgroup.mem_bot.mp x.2)
          rw [← hx1]
          exact hx
        simp [hmem] }
  Token := ℕ × ℂ
  insertion _ _ _ _ _ := 0

private def HC : YangMills.HilbertSpace := { carrier := ℂ }

private def LabC : FieldLabels := { carrier := ℂ }

private abbrev FieldC : ℕ → Type
  | 0 => ℂ
  | _ + 1 => EuclideanSpace ℂ (Fin 0)

private instance fieldAddC : (d : ℕ) → NormedAddCommGroup (FieldC d)
  | 0 => inferInstance
  | _ + 1 => inferInstance

private instance fieldSpaceC : (d : ℕ) → NormedSpace ℂ (FieldC d)
  | 0 => inferInstance
  | _ + 1 => inferInstance

private theorem fieldFiniteC : (d : ℕ) → FiniteDimensional ℂ (FieldC d)
  | 0 => inferInstance
  | _ + 1 => inferInstance

private def toLabelFun : (d : ℕ) → FieldC d →ₗ[ℂ] ℂ
  | 0 => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  | _ + 1 => (0 : EuclideanSpace ℂ (Fin 0) →ₗ[ℂ] ℂ)

private def projectC : CTriv.Token → (Σ d, FieldC d)
  | (0, v) => ⟨0, v⟩
  | (u + 1, _) => ⟨u + 1, (0 : EuclideanSpace ℂ (Fin 0))⟩

private theorem toLabelFun_injective (d : ℕ) : Function.Injective (toLabelFun d) := by
  cases d with
  | zero =>
    intro a b h
    exact h
  | succ _ =>
    intro a b _
    exact Subsingleton.elim a b

private theorem toLabelFun_covers :
    Function.Surjective (fun a : Σ d, FieldC d => toLabelFun a.1 a.2) := by
  intro c
  exact ⟨⟨0, c⟩, rfl⟩

private theorem projectC_surjective : Function.Surjective projectC := by
  intro a
  obtain ⟨d, v⟩ := a
  cases d with
  | zero => exact ⟨(0, v), rfl⟩
  | succ d =>
    refine ⟨(d + 1, 0), ?_⟩
    have h0 : v = (0 : EuclideanSpace ℂ (Fin 0)) := Subsingleton.elim _ _
    subst h0
    rfl

private def domC : Submodule ℂ ℂ := ⊤

private def vacC : domC := ⟨1, trivial⟩

private def fieldC (ℓ : ℂ) (f : YangMills.TestFunction) : domC →ₗ[ℂ] domC :=
  (ℓ * ∫ x : Spacetime, f x) • LinearMap.id

private def FSC : FieldSystem HC LabC where
  domain := domC
  vacuum := vacC
  field := by
    refine (LinearMap.mk₂ ℂ fieldC ?_ ?_ ?_ ?_ :
      ℂ →ₗ[ℂ] YangMills.TestFunction →ₗ[ℂ] (domC →ₗ[ℂ] domC))
    · intro a b f
      show ((a + b) * ∫ x : Spacetime, f x) • (LinearMap.id : domC →ₗ[ℂ] domC)
        = (a * ∫ x : Spacetime, f x) • (LinearMap.id : domC →ₗ[ℂ] domC)
          + (b * ∫ x : Spacetime, f x) • (LinearMap.id : domC →ₗ[ℂ] domC)
      rw [add_mul, add_smul]
    · intro c a f
      show ((c * a) * ∫ x : Spacetime, f x) • (LinearMap.id : domC →ₗ[ℂ] domC)
        = c • ((a * ∫ x : Spacetime, f x) • (LinearMap.id : domC →ₗ[ℂ] domC))
      rw [mul_assoc, smul_smul]
    · intro ℓ f g
      have h : (∫ x : Spacetime, (f + g) x)
          = (∫ x : Spacetime, f x) + ∫ x : Spacetime, g x :=
        integral_add (SchwartzMap.integrable f) (SchwartzMap.integrable g)
      show (ℓ * ∫ x : Spacetime, (f + g) x) • (LinearMap.id : domC →ₗ[ℂ] domC)
        = (ℓ * ∫ x : Spacetime, f x) • (LinearMap.id : domC →ₗ[ℂ] domC)
          + (ℓ * ∫ x : Spacetime, g x) • (LinearMap.id : domC →ₗ[ℂ] domC)
      rw [h, mul_add, add_smul]
    · intro c ℓ f
      have h : (∫ x : Spacetime, c • f x) = c • ∫ x : Spacetime, f x :=
        integral_smul c (fun x : Spacetime => f x)
      show (ℓ * ∫ x : Spacetime, c • f x) • (LinearMap.id : domC →ₗ[ℂ] domC)
        = c • ((ℓ * ∫ x : Spacetime, f x) • (LinearMap.id : domC →ₗ[ℂ] domC))
      rw [h]
      simp only [smul_eq_mul, smul_smul, mul_left_comm]

private def translationsC : TranslationAction HC where
  operator _ := ContinuousLinearMap.id ℂ HC.carrier
  identity := rfl
  add _ _ := rfl
  unitary _ _ := rfl
  stronglyContinuous _ := continuous_const

open Classical in
private def energyMomentumC : EnergyMomentumMeasure HC where
  projection region := if (0 : Spacetime) ∈ region then ContinuousLinearMap.id ℂ HC.carrier else 0
  empty := by simp
  univ := by simp
  intersection {left right} _ _ := by
    by_cases hl : (0 : Spacetime) ∈ left <;> by_cases hr : (0 : Spacetime) ∈ right
    · simp only [Set.mem_inter_iff, hl, hr, and_self, if_pos, ContinuousLinearMap.id_comp]
    · simp only [Set.mem_inter_iff, hl, hr, and_false, if_pos, if_neg, not_false_eq_true,
        ContinuousLinearMap.comp_zero]
    · simp only [Set.mem_inter_iff, hl, hr, false_and, if_neg, if_pos, not_false_eq_true,
        ContinuousLinearMap.zero_comp]
    · simp only [Set.mem_inter_iff, hl, hr, and_self, if_neg, not_false_eq_true,
        ContinuousLinearMap.zero_comp]
  selfAdjoint {region} _ := by
    by_cases h : (0 : Spacetime) ∈ region
    · rw [if_pos h, ContinuousLinearMap.adjoint_id]
    · rw [if_neg h, map_zero]
  countablyAdditive regions _ disjoint state := by
    by_cases hex : ∃ i, (0 : Spacetime) ∈ regions i
    · obtain ⟨i₀, hi₀⟩ := hex
      have hmem : (0 : Spacetime) ∈ ⋃ i, regions i := Set.mem_iUnion.mpr ⟨i₀, hi₀⟩
      have hfun : (fun i => (if (0 : Spacetime) ∈ regions i then
          ContinuousLinearMap.id ℂ HC.carrier else 0) state) =
          fun i => if i = i₀ then state else 0 := by
        funext i
        by_cases hi : i = i₀
        · subst hi; rw [if_pos hi₀, if_pos rfl]; exact ContinuousLinearMap.id_apply state
        · have hnot : (0 : Spacetime) ∉ regions i :=
            (Set.disjoint_left.mp (disjoint (Ne.symm hi))) hi₀
          rw [if_neg hi, if_neg hnot]; exact zero_apply state
      have hsum := hasSum_ite_eq i₀ state
      rw [← hfun] at hsum
      rw [if_pos hmem]
      simpa only [ContinuousLinearMap.id_apply] using hsum
    · have hnot : (0 : Spacetime) ∉ ⋃ i, regions i := by
        simpa [Set.mem_iUnion] using hex
      have hfun : (fun i => (if (0 : Spacetime) ∈ regions i then
          ContinuousLinearMap.id ℂ HC.carrier else 0) state) =
          fun _ => (0 : HC.carrier) := by
        funext i
        have hi : (0 : Spacetime) ∉ regions i := fun h => hex ⟨i, h⟩
        rw [if_neg hi]; exact zero_apply state
      rw [if_neg hnot, zero_apply, hfun]
      exact hasSum_zero
  diagonal z := ENNReal.ofReal (‖z‖ ^ 2) • Measure.dirac (0 : Spacetime)
  finite z := ⟨by simp⟩
  diagonalIdentity {region} hmeas state := by
    by_cases h0 : (0 : Spacetime) ∈ region
    · have hdir : (Measure.dirac (0 : Spacetime)) region = 1 := by
        rw [Measure.dirac_apply' _ hmeas]
        simp [h0]
      rw [if_pos h0]
      simp only [Measure.real_def, Measure.smul_apply, smul_eq_mul, hdir, mul_one,
        ENNReal.toReal_ofReal (sq_nonneg ‖state‖), ContinuousLinearMap.id_apply]
      simp [inner_self_eq_norm_sq_to_K]
    · have hdir : (Measure.dirac (0 : Spacetime)) region = 0 := by
        rw [Measure.dirac_apply' _ hmeas]
        simp [h0]
      rw [if_neg h0]
      simp [Measure.real_def, hdir]

private def lorentzOne : ProperLorentz :=
  ⟨1, by
    refine ⟨?_, ?_, ?_⟩
    · rw [Units.val_one, ContinuousLinearMap.one_def]
      exact LinearMap.det_id
    · intro x; simp [minkowskiSquare]
    · intro x; simp [forwardCone]⟩

private def lorentzMul (p q : ProperLorentz) : ProperLorentz :=
  ⟨p.1 * q.1, by
    refine ⟨?_, ?_, ?_⟩
    · have h : ((p.1 * q.1).val : Spacetime →ₗ[ℝ] Spacetime)
          = (p.1.val : Spacetime →ₗ[ℝ] Spacetime) ∘ₗ (q.1.val : Spacetime →ₗ[ℝ] Spacetime) := rfl
      rw [h, LinearMap.det_comp, p.2.1, q.2.1, mul_one]
    · intro x
      show minkowskiSquare (p.1.val (q.1.val x)) = minkowskiSquare x
      rw [p.2.2.1, q.2.2.1]
    · intro x
      show p.1.val (q.1.val x) ∈ forwardCone ↔ x ∈ forwardCone
      rw [p.2.2.2, q.2.2.2]⟩

private def pullbackEquiv (g : PoincareCoordinates) : Spacetime ≃L[ℝ] Spacetime where
  toFun := (g.1.val⁻¹).val
  invFun := g.1.val.val
  map_add' := (g.1.val⁻¹).val.map_add
  map_smul' := (g.1.val⁻¹).val.map_smul
  left_inv x := by change (g.1.val * g.1.val⁻¹).val x = x; simp
  right_inv x := by change (g.1.val⁻¹ * g.1.val).val x = x; simp
  continuous_toFun := (g.1.val⁻¹).val.continuous
  continuous_invFun := g.1.val.val.continuous

private def pullbackTest (g : PoincareCoordinates) (f : YangMills.TestFunction) :
    YangMills.TestFunction :=
  (f.compCLMOfContinuousLinearEquiv ℂ (pullbackEquiv g)).compSubConstCLM ℂ g.2

private def poincareC : PoincareAction HC LabC where
  Symmetry := PoincareCoordinates
  one := ⟨(lorentzOne, 0)⟩
  mul := ⟨fun p q => (lorentzMul p.1 q.1, p.1.val.val q.2 + p.2)⟩
  topology := inferInstance
  onStates _ := ContinuousLinearMap.id ℂ ℂ
  onLabels _ := LinearEquiv.refl ℂ ℂ
  onTests := pullbackTest
  pureTranslation x := (lorentzOne, x)
  coordinates := Homeomorph.refl _
  identity := rfl
  composition _ _ := rfl
  unitary _ _ := rfl
  stronglyContinuous _ := continuous_const
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates _ _ := ⟨rfl, rfl⟩
  translationCoordinates _ := ⟨rfl, rfl⟩
  pullback _ _ _ := rfl
  translationZero := rfl
  translationAdd x y := by
    change (lorentzOne, x + y) = (lorentzMul lorentzOne lorentzOne, lorentzOne.val.val y + x)
    refine Prod.ext (Subtype.ext (one_mul (1 : (Spacetime →L[ℝ] Spacetime)ˣ)).symm) ?_
    exact add_comm x y

private def adjointLabelC : ℂ →ₛₗ[starRingEnd ℂ] ℂ where
  toFun := starRingEnd ℂ
  map_add' := map_add _
  map_smul' r x := map_mul (starRingEnd ℂ) r x

private def theoryC : WightmanTheory HC LabC where
  fields := FSC
  adjointLabel := adjointLabelC
  translations := translationsC
  energyMomentum := energyMomentumC
  poincare := poincareC
  translationCompatibility _ := rfl

private def bumpC : ContDiffBump (0 : Spacetime) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def bumpTestC : YangMills.TestFunction :=
  (bumpC.hasCompactSupport.toSchwartzMap (bumpC.contDiff (n := (⊤ : ℕ∞)))).postcompCLM
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)

private theorem bumpTestC_integral_ne_zero : ∫ x : Spacetime, bumpTestC x ≠ 0 := by
  have hpos : 0 < ∫ x : Spacetime, bumpC x := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := (0 : Spacetime)) bumpC.continuous
      (bumpC.hasCompactSupport.toSchwartzMap (bumpC.contDiff (n := (⊤ : ℕ∞)))).integrable
      (fun _ => bumpC.nonneg) ?_
    have h1 : bumpC 0 = 1 :=
      bumpC.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    rw [h1]
    exact one_ne_zero
  have heq : (∫ x : Spacetime, bumpTestC x) = ((∫ x : Spacetime, bumpC x : ℝ) : ℂ) := by
    change (∫ x : Spacetime, ((bumpC x : ℝ) : ℂ)) = _
    exact integral_ofReal
  rw [heq]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)

open Classical in
private theorem theoryC_w0 : theoryC.W0 where
  spectralRepresentation state momentum := by
    rw [charFun_apply]
    change (∫ x : Spacetime, Complex.exp (⟪x, momentum⟫_ℝ * Complex.I)
      ∂(ENNReal.ofReal (‖state‖ ^ 2) • Measure.dirac (0 : Spacetime))) =
      inner ℂ state (ContinuousLinearMap.id ℂ HC.carrier state)
    rw [integral_smul_measure, integral_dirac]
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      ENNReal.toReal_ofReal (sq_nonneg ‖state‖), ContinuousLinearMap.id_apply]
    simp [inner_self_eq_norm_sq_to_K]
  positiveEnergy := by
    dsimp only [theoryC, energyMomentumC]
    have hsp : spatial (0 : Spacetime) = 0 := by ext i; rfl
    have h0 : (0 : Spacetime) ∈ forwardCone := by
      simp [forwardCone, hsp, time]
    rw [if_neg (Set.notMem_compl_iff.mpr h0)]
  uniqueVacuum state _ := by
    let c : ℂ := state
    refine ⟨c, ?_⟩
    change c * (1 : ℂ) = c
    exact mul_one c

private theorem theoryC_w1 : theoryC.W1 where
  domain :=
    { normalizedVacuum := by
        change ‖(1 : ℂ)‖ = 1
        exact norm_one
      denseDomain := by
        change Dense (⊤ : Set HC.carrier)
        exact dense_univ
      cyclicVacuum := by
        refine le_antisymm ?_ le_top
        intro z _
        let c : ℂ := z
        let v0 : HC.carrier := (theoryC.fields.vector []).1
        have h1 : v0 ∈ Submodule.span ℂ
            (Set.range fun word => (theoryC.fields.vector word).1) :=
          Submodule.subset_span ⟨[], rfl⟩
        have hz : c • v0 = z := by
          change c * (1 : ℂ) = c
          exact mul_one c
        rw [← hz]
        exact (Submodule.span ℂ
          (Set.range fun word => (theoryC.fields.vector word).1)).smul_mem c h1
      tempered label state := by
        have hcont : Continuous
            (SchwartzMap.integralCLM ℂ (volume : Measure Spacetime) :
              YangMills.TestFunction →L[ℂ] ℂ) :=
          ContinuousLinearMap.continuous _
        let ℓ : ℂ := label
        let s : ℂ := state.1
        have heq : (fun test : YangMills.TestFunction => (theoryC.fields.field label test state).1) =
            fun test => (ℓ * SchwartzMap.integralCLM ℂ (volume : Measure Spacetime) test) * s :=
          rfl
        rw [heq]
        exact (continuous_const.mul hcont).mul continuous_const }
  adjoint label test left right := by
    have hconj : (∫ x : Spacetime, conjugateTest test x) =
        starRingEnd ℂ (∫ x : Spacetime, test x) := by
      change (∫ x : Spacetime, starRingEnd ℂ (test x)) = _
      exact integral_conj
    let ℓ : ℂ := label
    let l : ℂ := left.1
    let r : ℂ := right.1
    change inner ℂ ((ℓ * ∫ x : Spacetime, test x) * l) r =
      inner ℂ l ((starRingEnd ℂ ℓ * ∫ x : Spacetime, conjugateTest test x) * r)
    rw [hconj, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul]
    ring

private theorem theoryC_w2 : theoryC.W2 where
  labelIdentity _ := rfl
  labelComposition _ _ _ := rfl
  domainInvariant _ _ _ := trivial
  vacuumInvariant _ := rfl
  fieldCovariance g label test state := by
    have hsub : (∫ x : Spacetime, test (pullbackEquiv g (x - g.2))) =
        ∫ x : Spacetime, test (pullbackEquiv g x) :=
      MeasureTheory.integral_sub_right_eq_self (fun x => test (pullbackEquiv g x)) g.2
    have hmap : Measure.map (pullbackEquiv g) volume = volume := by
      ext s hs
      rw [Measure.map_apply (pullbackEquiv g).continuous.measurable hs,
        Measure.addHaar_preimage_continuousLinearEquiv volume (pullbackEquiv g) s]
      have hdet : LinearMap.det ((pullbackEquiv g).symm : Spacetime →ₗ[ℝ] Spacetime) = 1 :=
        g.1.2.1
      rw [hdet, abs_one, ENNReal.ofReal_one, one_mul]
    have hlin : (∫ x : Spacetime, test (pullbackEquiv g x)) = ∫ x : Spacetime, test x := by
      have hint := MeasureTheory.integral_map (μ := (volume : Measure Spacetime))
        (pullbackEquiv g).continuous.measurable.aemeasurable
        test.continuous.aestronglyMeasurable
      rw [hmap] at hint
      exact hint.symm
    have hintEq : (∫ x : Spacetime, pullbackTest g test x) = ∫ x : Spacetime, test x := by
      change (∫ x : Spacetime, test (pullbackEquiv g (x - g.2))) = _
      exact hsub.trans hlin
    let ℓ : ℂ := label
    let s : ℂ := state.1
    change (ℓ * ∫ x : Spacetime, test x) * s =
      (ℓ * ∫ x : Spacetime, pullbackTest g test x) * s
    rw [hintEq]

private theorem theoryC_w3 : theoryC.W3 where
  locality leftLabel rightLabel leftTest rightTest _ state := by
    apply Subtype.ext
    let ℓ₁ : ℂ := leftLabel
    let ℓ₂ : ℂ := rightLabel
    let s : ℂ := state.1
    change (ℓ₁ * ∫ x : Spacetime, leftTest x) * ((ℓ₂ * ∫ x : Spacetime, rightTest x) * s) =
      (ℓ₂ * ∫ x : Spacetime, rightTest x) * ((ℓ₁ * ∫ x : Spacetime, leftTest x) * s)
    ring

private theorem theoryC_axioms : theoryC.Axioms where
  w0 := theoryC_w0
  w1 := theoryC_w1
  w2 := theoryC_w2
  w3 := theoryC_w3

private theorem theoryC_faithful : theoryC.fields.Faithful := by
  intro label hne
  refine ⟨bumpTestC, ?_⟩
  intro hzero
  have hval := congrArg (fun L : domC →ₗ[ℂ] domC => (L vacC).1) hzero
  let ℓ : ℂ := label
  change (ℓ * ∫ x : Spacetime, bumpTestC x) * (1 : ℂ) = 0 at hval
  rw [mul_one] at hval
  rcases mul_eq_zero.mp hval with h1 | h2
  · exact hne (show label = (0 : ℂ) from h1)
  · exact bumpTestC_integral_ne_zero h2

private theorem theoryC_acts :
    ∃ (a : Σ d, FieldC d) (f : YangMills.TestFunction),
      theoryC.fields.field (toLabelFun a.1 a.2) f ≠ 0 := by
  refine ⟨⟨0, (1 : ℂ)⟩, bumpTestC, ?_⟩
  intro hzero
  have hval := congrArg (fun L : domC →ₗ[ℂ] domC => (L vacC).1) hzero
  change ((1 : ℂ) * ∫ x : Spacetime, bumpTestC x) * (1 : ℂ) = 0 at hval
  rw [one_mul, mul_one] at hval
  exact bumpTestC_integral_ne_zero hval

open Classical in
private theorem theoryC_not_hasMassGap : ¬ HasMassGap theoryC := by
  rintro ⟨_, ⟨M, hM⟩⟩
  have hΔ : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  have hgap : MassGapAt theoryC (max M 0 + 1) := by
    refine ⟨hΔ, ?_⟩
    dsimp only [theoryC, energyMomentumC]
    have hnot : (0 : Spacetime) ∉ lowMassRegion (max M 0 + 1) := fun h => h.1 rfl
    rw [if_neg hnot]
  have hle := hM (max M 0 + 1) hgap
  linarith [le_max_left M 0]

/-! ### Step 4: signed rational enumeration -/

private def aOf (k : ℕ) : ℚ :=
  let u := (Nat.unpair k).1
  let u1 := (Nat.unpair u).1
  let u2 := (Nat.unpair u).2
  ((u2 : ℚ) + 1) / ((u1 : ℚ) + 1)

private def zOf (s : ℕ) : ℤ :=
  if s % 2 = 0 then ((s / 2 : ℕ) : ℤ) else -(((s / 2 + 1 : ℕ)) : ℤ)

private def sOf (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.natAbs else 2 * ((-z).natAbs - 1) + 1

private def qtilde (v : ℕ) : ℚ :=
  let s := (Nat.unpair v).1
  let r := (Nat.unpair v).2
  zOf s / ((r : ℚ) + 1)

private def mOf (k : ℕ) : ℤ :=
  ⌊(qtilde (Nat.unpair k).2 : ℝ) * (2 : ℝ) ^ k⌋

private def qOf (k : ℕ) : ℚ :=
  (2 * (mOf k : ℚ) + 1) / (2 : ℚ) ^ (k + 1)

private def aK (k : ℕ) : ℝ :=
  (aOf k : ℝ)

private def qK (k : ℕ) : ℝ :=
  (qOf k : ℝ)

private theorem aK_pos (k : ℕ) : 0 < aK k := by
  unfold aK aOf
  dsimp only
  push_cast
  positivity

private theorem zOf_sOf (z : ℤ) : zOf (sOf z) = z := by
  by_cases h : 0 ≤ z
  · have hs : sOf z = 2 * z.natAbs := by
      rw [sOf]
      exact if_pos h
    have h1 : (2 * z.natAbs) % 2 = 0 := by omega
    have h2 : 2 * z.natAbs / 2 = z.natAbs := by omega
    rw [hs, zOf, if_pos h1, h2]
    exact Int.natAbs_of_nonneg h
  · have hz : z < 0 := by omega
    have hs : sOf z = 2 * ((-z).natAbs - 1) + 1 := by
      rw [sOf]
      exact if_neg h
    have hna : 0 < (-z).natAbs := Int.natAbs_pos.mpr (by omega)
    have h1 : ¬ (2 * ((-z).natAbs - 1) + 1) % 2 = 0 := by omega
    have h2 : (2 * ((-z).natAbs - 1) + 1) / 2 = (-z).natAbs - 1 := by omega
    have h3 : (-z).natAbs - 1 + 1 = (-z).natAbs := by omega
    rw [hs, zOf, if_neg h1, h2, h3, Int.natAbs_of_nonneg (by omega)]
    omega

private theorem qOf_injective : Function.Injective qOf := by
  have hmain : ∀ a b : ℕ, a < b → qOf a ≠ qOf b := by
    intro a b hab hq
    have hpow : ∀ n : ℕ, ((2 : ℚ) ^ (n + 1)) ≠ 0 := fun n => by positivity
    rw [qOf, qOf, div_eq_div_iff (hpow a) (hpow b)] at hq
    have hb : b + 1 = (b - a) + (a + 1) := by omega
    rw [hb, pow_add] at hq
    have h2 : ((2 * (mOf a : ℚ) + 1) * (2 : ℚ) ^ (b - a)) * (2 : ℚ) ^ (a + 1) =
        (2 * (mOf b : ℚ) + 1) * (2 : ℚ) ^ (a + 1) := by
      rw [mul_assoc]
      exact hq
    have hq' : (2 * (mOf a : ℚ) + 1) * (2 : ℚ) ^ (b - a) = 2 * (mOf b : ℚ) + 1 :=
      mul_right_cancel₀ (hpow a) h2
    have hZ : (2 * mOf a + 1) * 2 ^ (b - a) = 2 * mOf b + 1 := by
      have hcast : (((2 * mOf a + 1) * 2 ^ (b - a) : ℤ) : ℚ) =
          (((2 * mOf b + 1 : ℤ)) : ℚ) := by
        push_cast
        exact hq'
      exact_mod_cast hcast
    have hodd : (2 * mOf b + 1) % 2 = 1 := by omega
    have heven : ((2 * mOf a + 1) * 2 ^ (b - a)) % 2 = 0 := by
      obtain ⟨d, hd⟩ : ∃ d : ℕ, b - a = d + 1 := ⟨b - a - 1, by omega⟩
      rw [hd, pow_succ]
      have hx : (2 * mOf a + 1) * (2 ^ d * 2) = ((2 * mOf a + 1) * 2 ^ d) * 2 := by ring
      rw [hx]
      omega
    omega
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmain i j hlt hij
  · exact hmain j i hgt hij.symm

private theorem qK_injective : Function.Injective qK := by
  intro i j hij
  apply qOf_injective
  have h : ((qOf i : ℚ) : ℝ) = ((qOf j : ℚ) : ℝ) := hij
  exact Rat.cast_injective h

private theorem abs_qK_sub_qtilde (k : ℕ) :
    |qK k - (qtilde (Nat.unpair k).2 : ℝ)| ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by
  set x : ℝ := (qtilde (Nat.unpair k).2 : ℝ) * (2 : ℝ) ^ k with hx
  have hfl : (mOf k : ℝ) ≤ x := by
    rw [mOf, hx]
    exact Int.floor_le _
  have hlt : x < (mOf k : ℝ) + 1 := by
    rw [mOf, hx]
    exact Int.lt_floor_add_one _
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hqK : qK k = (2 * (mOf k : ℝ) + 1) / (2 : ℝ) ^ (k + 1) := by
    unfold qK qOf
    push_cast
    try ring
  rw [hqK]
  have hsub : (2 * (mOf k : ℝ) + 1) / (2 : ℝ) ^ (k + 1) - (qtilde (Nat.unpair k).2 : ℝ) =
      (2 * (mOf k : ℝ) + 1 - 2 * x) / (2 : ℝ) ^ (k + 1) := by
    rw [hx, eq_div_iff (ne_of_gt hpow), sub_mul, div_mul_cancel₀ _ (ne_of_gt hpow)]
    ring
  have habs : |2 * (mOf k : ℝ) + 1 - 2 * x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [hsub, abs_div, abs_of_pos hpow, ← one_div]
  exact div_le_div_of_nonneg_right habs hpow.le

private theorem nat_le_pair_right (a b : ℕ) : b ≤ Nat.pair a b := by
  unfold Nat.pair
  by_cases h : a < b
  · rw [if_pos h]
    have hb : 1 ≤ b := by omega
    have hmul : b * 1 ≤ b * b := Nat.mul_le_mul_left b hb
    rw [Nat.mul_one] at hmul
    exact le_trans hmul (Nat.le_add_right (b * b) a)
  · rw [if_neg h]
    exact Nat.le_add_left b (a * a + a)

private theorem nat_lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 < 2 ^ n := pow_pos (by norm_num) n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
    omega

private theorem exists_aK_qK_in_box_gt (A1 A2 Q1 Q2 : ℝ) (hA1 : 0 < A1) (hA : A1 < A2)
    (hQ : Q1 < Q2) (K : ℕ) :
    ∃ k > K, A1 < aK k ∧ aK k < A2 ∧ Q1 < qK k ∧ qK k < Q2 := by
  set δ : ℝ := min (Q2 - Q1) 1 with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) one_pos
  obtain ⟨r0, hr0⟩ := exists_nat_gt (4 * δ⁻¹)
  set r : ℕ := max r0 (K + 1) with hrdef
  have hKr : K < r := by
    have h : K + 1 ≤ r := le_max_right r0 (K + 1)
    omega
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hrbig : 4 * δ⁻¹ < (r : ℝ) + 1 := by
    have h1 : 4 * δ⁻¹ < (r0 : ℝ) := hr0
    have h2 : (r0 : ℝ) ≤ (r : ℝ) := by
      have h3 : r0 ≤ r := le_max_left r0 (K + 1)
      exact_mod_cast h3
    linarith
  have h3 : (4 : ℝ) < ((r : ℝ) + 1) * δ := by
    have h := mul_lt_mul_of_pos_right hrbig hδpos
    have hl : (4 : ℝ) * δ⁻¹ * δ = 4 := by
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hδpos), mul_one]
    rwa [hl] at h
  have hinv : ((r : ℝ) + 1)⁻¹ < δ / 4 := by
    have t1 : (4 : ℝ) * ((r : ℝ) + 1)⁻¹ < δ := by
      have h := mul_lt_mul_of_pos_right h3 (inv_pos.mpr hrpos)
      have hr : (((r : ℝ) + 1) * δ) * ((r : ℝ) + 1)⁻¹ = δ := by
        rw [mul_comm ((r : ℝ) + 1) δ, mul_assoc, mul_inv_cancel₀ (ne_of_gt hrpos), mul_one]
      rwa [hr] at h
    have t2 : ((r : ℝ) + 1)⁻¹ < δ * 4⁻¹ := by
      have h := mul_lt_mul_of_pos_right t1 (by norm_num : (0 : ℝ) < 4⁻¹)
      have hl : (4 : ℝ) * ((r : ℝ) + 1)⁻¹ * 4⁻¹ = ((r : ℝ) + 1)⁻¹ := by ring
      rwa [hl] at h
    rw [div_eq_mul_inv]
    exact t2
  set z : ℤ := ⌊(Q1 + δ / 4) * ((r : ℝ) + 1)⌋ + 1 with hzdef
  set s : ℕ := sOf z with hsdef
  set v : ℕ := Nat.pair s r with hvdef
  have hrv : r ≤ v := by
    rw [hvdef]
    exact nat_le_pair_right s r
  obtain ⟨u1, hu1⟩ := exists_nat_gt ((A2 - A1)⁻¹)
  have hAdiff : 0 < A2 - A1 := by linarith
  have hu1big : (1 : ℝ) < (A2 - A1) * ((u1 : ℝ) + 1) := by
    have h2 : (1 : ℝ) < (A2 - A1) * (u1 : ℝ) := by
      have h := mul_lt_mul_of_pos_left hu1 hAdiff
      rwa [mul_inv_cancel₀ (ne_of_gt hAdiff)] at h
    nlinarith [h2, hAdiff]
  set u2 : ℕ := Nat.floor (A1 * ((u1 : ℝ) + 1)) with hu2def
  set u : ℕ := Nat.pair u1 u2 with hudef
  set k : ℕ := Nat.pair u v with hkdef
  have hvk : v ≤ k := by
    rw [hkdef]
    exact nat_le_pair_right u v
  have hKk : K < k := by omega
  have hunp1 : (Nat.unpair k).1 = u := by simp [hkdef, Nat.unpair_pair]
  have hunp2 : (Nat.unpair k).2 = v := by simp [hkdef, Nat.unpair_pair]
  have hunpu1 : (Nat.unpair u).1 = u1 := by simp [hudef, Nat.unpair_pair]
  have hunpu2 : (Nat.unpair u).2 = u2 := by simp [hudef, Nat.unpair_pair]
  have haKeq : aK k = ((u2 : ℝ) + 1) / ((u1 : ℝ) + 1) := by
    have h2 : aOf k = ((u2 : ℚ) + 1) / ((u1 : ℚ) + 1) := by
      simp [aOf, hunp1, hunpu1, hunpu2]
    rw [aK, h2]
    push_cast
    try ring
  have hfl1 : (u2 : ℝ) ≤ A1 * ((u1 : ℝ) + 1) := by
    rw [hu2def]
    exact Nat.floor_le (by positivity)
  have hfl2 : A1 * ((u1 : ℝ) + 1) < (u2 : ℝ) + 1 := by
    rw [hu2def]
    exact Nat.lt_floor_add_one _
  have hu1posR : (0 : ℝ) < (u1 : ℝ) + 1 := by positivity
  have hA1lt : A1 < aK k := by
    rw [haKeq]
    have heq : A1 * ((u1 : ℝ) + 1) / ((u1 : ℝ) + 1) = A1 := by
      rw [mul_div_assoc, div_self (ne_of_gt hu1posR), mul_one]
    rw [← heq]
    exact div_lt_div_of_pos_right hfl2 hu1posR
  have hA2gt : aK k < A2 := by
    rw [haKeq]
    have hmain : ((u2 : ℝ) + 1) < A2 * ((u1 : ℝ) + 1) := by nlinarith [hfl1, hu1big]
    have heq : A2 * ((u1 : ℝ) + 1) / ((u1 : ℝ) + 1) = A2 := by
      rw [mul_div_assoc, div_self (ne_of_gt hu1posR), mul_one]
    rw [← heq]
    exact div_lt_div_of_pos_right hmain hu1posR
  have hqtilde : (qtilde v : ℝ) = (z : ℝ) / ((r : ℝ) + 1) := by
    have h1 : qtilde v = zOf s / ((r : ℚ) + 1) := by
      simp [qtilde, hvdef, Nat.unpair_pair]
    rw [h1, hsdef, zOf_sOf]
    push_cast
    try ring
  have hX1 : ((⌊(Q1 + δ / 4) * ((r : ℝ) + 1)⌋ : ℤ) : ℝ) ≤ (Q1 + δ / 4) * ((r : ℝ) + 1) :=
    Int.floor_le _
  have hX2 : (Q1 + δ / 4) * ((r : ℝ) + 1) <
      ((⌊(Q1 + δ / 4) * ((r : ℝ) + 1)⌋ : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hzc : (z : ℝ) = ((⌊(Q1 + δ / 4) * ((r : ℝ) + 1)⌋ : ℤ) : ℝ) + 1 := by
    rw [hzdef]
    simp
  have hQ1' : Q1 + δ / 4 < (qtilde v : ℝ) := by
    rw [hqtilde, hzc]
    have hlt := div_lt_div_of_pos_right hX2 hrpos
    have heq : (Q1 + δ / 4) * ((r : ℝ) + 1) / ((r : ℝ) + 1) = Q1 + δ / 4 := by
      rw [mul_div_assoc, div_self (ne_of_gt hrpos), mul_one]
    rw [heq] at hlt
    exact hlt
  have hQ2' : (qtilde v : ℝ) < Q1 + δ / 2 := by
    rw [hqtilde, hzc]
    have hstep : (1 : ℝ) < ((r : ℝ) + 1) * (δ / 4) := by
      have h := mul_lt_mul_of_pos_left hinv hrpos
      rwa [mul_inv_cancel₀ (ne_of_gt hrpos)] at h
    have hmain : ((⌊(Q1 + δ / 4) * ((r : ℝ) + 1)⌋ : ℤ) : ℝ) + 1 <
        (Q1 + δ / 2) * ((r : ℝ) + 1) := by nlinarith [hX1, hstep]
    have heq : (Q1 + δ / 2) * ((r : ℝ) + 1) / ((r : ℝ) + 1) = Q1 + δ / 2 := by
      rw [mul_div_assoc, div_self (ne_of_gt hrpos), mul_one]
    rw [← heq]
    exact div_lt_div_of_pos_right hmain hrpos
  have hpow_lt : ((2 : ℝ) ^ (k + 1))⁻¹ < δ / 4 := by
    have h4 : ((r : ℝ) + 1) < ((2 : ℝ) ^ (k + 1)) := by
      have h : r + 1 < 2 ^ (k + 1) :=
        lt_of_le_of_lt (by omega : r + 1 ≤ k + 1) (nat_lt_two_pow_self (k + 1))
      have h5 : ((r + 1 : ℕ) : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h
      have e1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by simp
      have e2 : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by simp
      rw [e1, e2] at h5
      exact h5
    have hB : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have s1 : (1 : ℝ) < ((r : ℝ) + 1) * (δ / 4) := by
      have h := mul_lt_mul_of_pos_left hinv hrpos
      rwa [mul_inv_cancel₀ (ne_of_gt hrpos)] at h
    have s2 : ((r : ℝ) + 1) * (δ / 4) < ((2 : ℝ) ^ (k + 1)) * (δ / 4) :=
      mul_lt_mul_of_pos_right h4 (by linarith)
    have s3 : (1 : ℝ) < ((2 : ℝ) ^ (k + 1)) * (δ / 4) := lt_trans s1 s2
    have h := mul_lt_mul_of_pos_left s3 (inv_pos.mpr hB)
    have hl : ((2 : ℝ) ^ (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 1) * (δ / 4)) = δ / 4 := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hB), one_mul]
    rw [mul_one, hl] at h
    exact h
  refine ⟨k, hKk, hA1lt, hA2gt, ?_, ?_⟩
  · have h := abs_qK_sub_qtilde k
    rw [hunp2] at h
    have h1 : |qK k - (qtilde v : ℝ)| < δ / 4 := lt_of_le_of_lt h hpow_lt
    have h2 := abs_lt.mp h1
    linarith [h2.1, hQ1']
  · have h := abs_qK_sub_qtilde k
    rw [hunp2] at h
    have h1 : |qK k - (qtilde v : ℝ)| < δ / 4 := lt_of_le_of_lt h hpow_lt
    have h2 := abs_lt.mp h1
    have hδQ : δ ≤ Q2 - Q1 := by
      rw [hδdef]
      exact min_le_left _ _
    linarith [h2.2, hQ2', hδQ]

private theorem exists_distinct_aK_qK {m : ℕ} (A1 A2 Q1 Q2 : Fin m → ℝ)
    (hA1 : ∀ s, 0 < A1 s) (hA : ∀ s, A1 s < A2 s) (hQ : ∀ s, Q1 s < Q2 s) :
    ∃ k : Fin m → ℕ, Function.Injective k ∧
      ∀ s, A1 s < aK (k s) ∧ aK (k s) < A2 s ∧ Q1 s < qK (k s) ∧ qK (k s) < Q2 s := by
  revert A1 A2 Q1 Q2 hA1 hA hQ
  induction m with
  | zero =>
    intro A1 A2 Q1 Q2 hA1 hA hQ
    refine ⟨Fin.elim0, ?_, fun s => s.elim0⟩
    intro s
    exact s.elim0
  | succ m ih =>
    intro A1 A2 Q1 Q2 hA1 hA hQ
    obtain ⟨k0, hk0_inj, hk0_box⟩ :=
      ih (fun s : Fin m => A1 s.castSucc) (fun s : Fin m => A2 s.castSucc)
        (fun s : Fin m => Q1 s.castSucc) (fun s : Fin m => Q2 s.castSucc)
        (fun s => hA1 (Fin.castSucc s)) (fun s => hA (Fin.castSucc s))
        (fun s => hQ (Fin.castSucc s))
    set K : ℕ := Finset.univ.sup k0 with hKdef
    have hKbound : ∀ s : Fin m, k0 s ≤ K := by
      intro s
      rw [hKdef]
      exact Finset.le_sup (f := k0) (Finset.mem_univ s)
    obtain ⟨kLast, hkLast_gt, hkLast_box⟩ :=
      exists_aK_qK_in_box_gt (A1 (Fin.last m)) (A2 (Fin.last m)) (Q1 (Fin.last m))
        (Q2 (Fin.last m)) (hA1 (Fin.last m)) (hA (Fin.last m)) (hQ (Fin.last m)) K
    refine ⟨Fin.snoc k0 kLast, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij
        revert hij
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          rfl
        · intro hij
          simp [Fin.snoc_castSucc, Fin.snoc_last] at hij
          have hle := hKbound j'
          have hfr : False := by omega
          exact hfr.elim
      · intro hij
        revert hij
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij
          simp [Fin.snoc_castSucc, Fin.snoc_last] at hij
          have hle := hKbound i'
          have hfr : False := by omega
          exact hfr.elim
        · intro hij
          simp only [Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hk0_inj hij)
    · intro s
      refine Fin.lastCases ?_ (fun s' => ?_) s
      · simp only [Fin.snoc_last]
        exact hkLast_box
      · simp only [Fin.snoc_castSucc]
        exact hk0_box s'

private def etaK (k : ℕ) : ℝ :=
  min (aK k / 8)
    (Real.sqrt ((3 / 25 : ℝ) / (2 * 4 ^ k + 2 ^ (k + 2) * aK k ^ 2 + 1)))

private def Mk (k : ℕ) : ℝ := (4 : ℝ) ^ k / aK k ^ 2 + (2 : ℝ) ^ (k + 1)

private def Hk (k : ℕ) (w : ℂ) : ℂ :=
  -(((aK k : ℂ) ^ 2 - w ^ 2) ^ (-2 : ℤ)) - (Mk k : ℂ)

private def Fk (k : ℕ) (w : ℂ) (y : ℝ) : ℂ :=
  if y = qK k then 0
  else ((Real.exp (-(Mk k) ^ 2) : ℝ) : ℂ) *
    Complex.exp (((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) * Hk k w)

private def F (w : ℂ) (y : ℝ) : ℂ := ∑' k, Fk k w y

private theorem etaK_pos (k : ℕ) : 0 < etaK k := by
  unfold etaK
  rw [lt_min_iff]
  constructor
  · have := aK_pos k
    linarith
  · apply Real.sqrt_pos.mpr
    apply div_pos (by norm_num)
    have h1 : (0 : ℝ) ≤ 4 ^ k := by positivity
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2) * aK k ^ 2 := by positivity
    linarith

private theorem two_pow_le_Mk (k : ℕ) : (2 : ℝ) ^ (k + 1) ≤ Mk k := by
  unfold Mk
  have h : (0 : ℝ) ≤ (4 : ℝ) ^ k / aK k ^ 2 := by
    apply div_nonneg (by positivity)
    positivity
  linarith

private theorem Mk_pos (k : ℕ) : 0 < Mk k := by
  have h := two_pow_le_Mk k
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  linarith

private theorem sq_norm_aK_sq_sub_sq (k : ℕ) (w : ℂ) :
    4 * aK k ^ 2 * w.im ^ 2 ≤ ‖(aK k : ℂ) ^ 2 - w ^ 2‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((aK k : ℂ) ^ 2 - w ^ 2).re = aK k ^ 2 - w.re ^ 2 + w.im ^ 2 := by
    simp only [pow_two, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have him : ((aK k : ℂ) ^ 2 - w ^ 2).im = -(2 * w.re * w.im) := by
    simp only [pow_two, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hre, him]
  nlinarith [sq_nonneg (aK k ^ 2 - (w.re ^ 2 + w.im ^ 2))]

private theorem aK_sq_sub_sq_ne_zero (k : ℕ) {w : ℂ} (hw : 0 < w.im) :
    (aK k : ℂ) ^ 2 - w ^ 2 ≠ 0 := by
  intro h0
  have hsq := sq_norm_aK_sq_sub_sq k w
  rw [h0, norm_zero] at hsq
  have hA : (0 : ℝ) < aK k ^ 2 := by
    have := aK_pos k
    positivity
  have hw2 : (0 : ℝ) < w.im ^ 2 := by positivity
  have hpos : (0 : ℝ) < 4 * aK k ^ 2 * w.im ^ 2 := by positivity
  linarith

private theorem re_Hk_le (k : ℕ) {w : ℂ} (hw : 0 < w.im) :
    (Hk k w).re ≤ (4 * aK k ^ 2 * w.im ^ 2)⁻¹ - Mk k := by
  set z : ℂ := (aK k : ℂ) ^ 2 - w ^ 2 with hz
  have hzne : z ≠ 0 := by
    rw [hz]
    exact aK_sq_sub_sq_ne_zero k hw
  have hsq : 4 * aK k ^ 2 * w.im ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hz]
    exact sq_norm_aK_sq_sub_sq k w
  have hden : (0 : ℝ) < 4 * aK k ^ 2 * w.im ^ 2 := by
    have := aK_pos k
    positivity
  have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hzne
  have hre : (Hk k w).re = -(z ^ (-2 : ℤ)).re - Mk k := by
    unfold Hk
    rw [← hz]
    simp
  rw [hre]
  have hpow : z ^ (-2 : ℤ) = (z⁻¹) ^ 2 := by
    have h1 : (-2 : ℤ) = -((2 : ℕ) : ℤ) := by norm_num
    rw [h1, zpow_neg, zpow_natCast, inv_pow]
  rw [hpow]
  have hre2 : ((z⁻¹) ^ 2).re = (z⁻¹).re ^ 2 - (z⁻¹).im ^ 2 := by
    simp only [pow_two, Complex.mul_re]
  rw [hre2]
  have hbound : (z⁻¹).im ^ 2 ≤ (‖z‖ ^ 2)⁻¹ := by
    have habs : |(z⁻¹).im| ≤ ‖z⁻¹‖ := Complex.abs_im_le_norm z⁻¹
    have hsqim : (z⁻¹).im ^ 2 ≤ ‖z⁻¹‖ ^ 2 := by
      have h1 : |(z⁻¹).im| ^ 2 = (z⁻¹).im ^ 2 := sq_abs _
      nlinarith [habs, abs_nonneg (z⁻¹).im, norm_nonneg z⁻¹]
    have hn : ‖z⁻¹‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by
      rw [norm_inv, inv_pow]
    linarith
  have hmono : (‖z‖ ^ 2)⁻¹ ≤ (4 * aK k ^ 2 * w.im ^ 2)⁻¹ := inv_anti₀ hden hsq
  nlinarith [hbound, hmono, sq_nonneg (z⁻¹).re]

private theorem re_Hk_le_neg_two_pow (k : ℕ) {w : ℂ}
    (hw : (2 : ℝ) ^ (-(k : ℤ)) ≤ w.im) : (Hk k w).re ≤ -((2 : ℝ) ^ (k + 1)) := by
  have hwpos : (0 : ℝ) < w.im :=
    lt_of_lt_of_le (by positivity) hw
  have h1 := re_Hk_le k hwpos
  have hAre : (0 : ℝ) < aK k ^ 2 := by
    have := aK_pos k
    positivity
  have hv2 : ((4 : ℝ) ^ k)⁻¹ ≤ w.im ^ 2 := by
    have h2k : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hle : ((2 : ℝ) ^ k)⁻¹ ≤ w.im := by
      rw [← h2k]
      exact hw
    have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
    have hsq := pow_le_pow_left₀ hnn hle 2
    have heq : (((2 : ℝ) ^ k)⁻¹) ^ 2 = ((4 : ℝ) ^ k)⁻¹ := by
      have h4k : ((4 : ℝ) ^ k) = ((2 : ℝ) ^ k) ^ 2 := by
        rw [sq, ← pow_add, show k + k = 2 * k by ring, pow_mul]
        norm_num
      rw [h4k, inv_pow]
    rwa [heq] at hsq
  have hbig : aK k ^ 2 / (4 : ℝ) ^ k ≤ 4 * aK k ^ 2 * w.im ^ 2 := by
    have hA2 : (0 : ℝ) ≤ aK k ^ 2 := le_of_lt hAre
    have h1' : aK k ^ 2 * ((4 : ℝ) ^ k)⁻¹ ≤ aK k ^ 2 * w.im ^ 2 :=
      mul_le_mul_of_nonneg_left hv2 hA2
    have h2' : aK k ^ 2 / (4 : ℝ) ^ k = aK k ^ 2 * ((4 : ℝ) ^ k)⁻¹ := by
      rw [div_eq_mul_inv]
    have h3' : (0 : ℝ) ≤ aK k ^ 2 * w.im ^ 2 := mul_nonneg hA2 (sq_nonneg _)
    linarith
  have hsmall : (0 : ℝ) < aK k ^ 2 / (4 : ℝ) ^ k := by
    apply div_pos hAre (by positivity)
  have hlt : (4 * aK k ^ 2 * w.im ^ 2)⁻¹ ≤ (aK k ^ 2 / (4 : ℝ) ^ k)⁻¹ :=
    inv_anti₀ hsmall hbig
  have hval : (aK k ^ 2 / (4 : ℝ) ^ k)⁻¹ = (4 : ℝ) ^ k / aK k ^ 2 := by
    rw [inv_div]
  have hlt' : (4 * aK k ^ 2 * w.im ^ 2)⁻¹ ≤ (4 : ℝ) ^ k / aK k ^ 2 := by
    rw [← hval]
    exact hlt
  have hMk : Mk k = (4 : ℝ) ^ k / aK k ^ 2 + (2 : ℝ) ^ (k + 1) := rfl
  rw [hMk] at h1
  linarith

private theorem norm_Fk_le_of_im_ge (k : ℕ) {w : ℂ}
    (hw : (2 : ℝ) ^ (-(k : ℤ)) ≤ w.im) (y : ℝ) :
    ‖Fk k w y‖ ≤ Real.exp (-(Mk k) ^ 2) := by
  unfold Fk
  by_cases hy : y = qK k
  · rw [if_pos hy, norm_zero]
    exact le_of_lt (Real.exp_pos _)
  · rw [if_neg hy, norm_mul]
    have hnorm_first : ‖((Real.exp (-(Mk k) ^ 2) : ℝ) : ℂ)‖ = Real.exp (-(Mk k) ^ 2) := by
      rw [Complex.norm_real]
      exact abs_of_pos (Real.exp_pos _)
    rw [hnorm_first]
    have hnorm_second :
        ‖Complex.exp (((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) * Hk k w)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : ((((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) * Hk k w)).re
          = Real.exp (1 / (y - qK k) ^ 2) * (Hk k w).re := Complex.re_ofReal_mul _ _
      rw [hre]
      have hpos : (0 : ℝ) < Real.exp (1 / (y - qK k) ^ 2) := Real.exp_pos _
      have hH := re_Hk_le_neg_two_pow k hw
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      have hle0 : Real.exp (1 / (y - qK k) ^ 2) * (Hk k w).re ≤ 0 := by
        nlinarith [hH, hpos]
      have hexp := Real.exp_le_exp.mpr (show Real.exp (1 / (y - qK k) ^ 2) * (Hk k w).re
          ≤ (0 : ℝ) from hle0)
      rw [Real.exp_zero] at hexp
      exact hexp
    have hpos := Real.exp_pos (-(Mk k) ^ 2)
    nlinarith [hnorm_second, hpos]

private theorem summable_exp_neg_Mk_sq : Summable (fun k => Real.exp (-(Mk k) ^ 2)) := by
  have hr0 : (0 : ℝ) ≤ Real.exp (-4) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-4) < 1 := by
    have h := Real.exp_lt_exp.mpr (show (-4 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero] at h
    exact h
  have hgeo : Summable (fun k : ℕ => (Real.exp (-4)) ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  have h4lin : ∀ k : ℕ, 4 * ((k : ℝ) + 1) ≤ (4 : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      have hpow : (4 : ℝ) ^ (m + 1 + 1) = (4 : ℝ) ^ (m + 1) * 4 := pow_succ _ _
      push_cast
      rw [hpow]
      nlinarith [ih]
  refine Summable.of_nonneg_of_le (fun k => le_of_lt (Real.exp_pos _)) ?_ hgeo
  intro k
  have hsqMk : 4 * ((k : ℝ) + 1) ≤ (Mk k) ^ 2 := by
    have h1 : ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ (Mk k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (two_pow_le_Mk k) 2
    have h2 : ((2 : ℝ) ^ (k + 1)) ^ 2 = (4 : ℝ) ^ (k + 1) := by
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
      norm_num
    have h3 := h4lin k
    linarith
  have hexp_le : Real.exp (-(Mk k) ^ 2) ≤ Real.exp (-(4 * ((k : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    have := hsqMk
    nlinarith
  have hval : Real.exp (-(4 * ((k : ℝ) + 1))) = (Real.exp (-4)) ^ (k + 1) := by
    rw [show -(4 * ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) * (-4) by push_cast; ring]
    rw [Real.exp_nat_mul]
  have hstep : (Real.exp (-4)) ^ (k + 1) ≤ (Real.exp (-4)) ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr0 k) (le_of_lt hr1)
  exact hexp_le.trans (hval.le.trans hstep)

private theorem tsum_exp_neg_Mk_sq_lt : (∑' k, Real.exp (-(Mk k) ^ 2)) < 1 / 50 := by
  have hr0 : (0 : ℝ) ≤ Real.exp (-4) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-4) < 1 := by
    have h := Real.exp_lt_exp.mpr (show (-4 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero] at h
    exact h
  have hgeo : Summable (fun k : ℕ => (Real.exp (-4)) ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  have hsum5 : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have hval5 : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 65 / 24 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    rw [← hval5]
    exact hsum5
  have hexp4eq : (Real.exp 1) ^ 4 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpow4 : (65 / 24 : ℝ) ^ 4 ≤ Real.exp 4 := by
    rw [← hexp4eq]
    exact pow_le_pow_left₀ (by norm_num) hexp1 4
  have h53 : Real.exp (-4) < 1 / 53 := by
    rw [Real.exp_neg]
    have hb53 : (0 : ℝ) < 53 := by norm_num
    have h4 : (53 : ℝ) < Real.exp 4 := by
      have h53' : (53 : ℝ) < (65 / 24 : ℝ) ^ 4 := by norm_num
      linarith
    have hinv : (Real.exp 4)⁻¹ < (53 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos 4) hb53).mpr h4
    rw [show (1 : ℝ) / 53 = (53 : ℝ)⁻¹ by norm_num]
    exact hinv
  have h4lin : ∀ k : ℕ, 4 * ((k : ℝ) + 1) ≤ (4 : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      have hpow : (4 : ℝ) ^ (m + 1 + 1) = (4 : ℝ) ^ (m + 1) * 4 := pow_succ _ _
      push_cast
      rw [hpow]
      nlinarith [ih]
  have hle_term : ∀ k : ℕ, Real.exp (-(Mk k) ^ 2) ≤ (Real.exp (-4)) ^ (k + 1) := by
    intro k
    have hsqMk : 4 * ((k : ℝ) + 1) ≤ (Mk k) ^ 2 := by
      have h1 : ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ (Mk k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (two_pow_le_Mk k) 2
      have h2 : ((2 : ℝ) ^ (k + 1)) ^ 2 = (4 : ℝ) ^ (k + 1) := by
        rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
        norm_num
      have h3 := h4lin k
      linarith
    have hexp_le : Real.exp (-(Mk k) ^ 2) ≤ Real.exp (-(4 * ((k : ℝ) + 1))) := by
      apply Real.exp_le_exp.mpr
      have := hsqMk
      nlinarith
    have hval : Real.exp (-(4 * ((k : ℝ) + 1))) = (Real.exp (-4)) ^ (k + 1) := by
      rw [show -(4 * ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) * (-4) by push_cast; ring]
      rw [Real.exp_nat_mul]
    exact hexp_le.trans hval.le
  have hf : Summable (fun k : ℕ => (Real.exp (-4)) ^ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hr0 _) ?_ hgeo
    intro k
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr0 k) (le_of_lt hr1)
  have htsum_le : (∑' k, Real.exp (-(Mk k) ^ 2))
      ≤ ∑' k : ℕ, (Real.exp (-4)) ^ (k + 1) :=
    Summable.tsum_le_tsum hle_term summable_exp_neg_Mk_sq hf
  have hsum_geo : ∑' k : ℕ, (Real.exp (-4)) ^ (k + 1)
      = Real.exp (-4) * (1 - Real.exp (-4))⁻¹ := by
    have hfun : (fun k : ℕ => (Real.exp (-4)) ^ (k + 1))
        = fun k : ℕ => Real.exp (-4) * (Real.exp (-4)) ^ k := by
      funext k
      rw [pow_succ']
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hpos1 : (0 : ℝ) < (1 - Real.exp (-4))⁻¹ := by
    apply inv_pos.mpr
    linarith [Real.exp_pos (-4)]
  have hinv_le : (1 - Real.exp (-4))⁻¹ ≤ 53 / 52 := by
    have hb : (0 : ℝ) < 52 / 53 := by norm_num
    have hba : (52 / 53 : ℝ) ≤ 1 - Real.exp (-4) := by linarith
    have h := inv_anti₀ hb hba
    calc (1 - Real.exp (-4))⁻¹ ≤ (52 / 53)⁻¹ := h
      _ = 53 / 52 := by norm_num
  have hprod : Real.exp (-4) * (1 - Real.exp (-4))⁻¹ < 1 / 52 := by
    have h1 : Real.exp (-4) * (1 - Real.exp (-4))⁻¹ < (1 / 53) * (1 - Real.exp (-4))⁻¹ :=
      mul_lt_mul_of_pos_right h53 hpos1
    have h2 : (1 / 53) * (1 - Real.exp (-4))⁻¹ ≤ (1 / 53) * (53 / 52) :=
      mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    have h3 : (1 / 53) * (53 / 52) = 1 / 52 := by norm_num
    linarith
  have hfinal : (1 : ℝ) / 52 < 1 / 50 := by norm_num
  linarith [htsum_le, hsum_geo, hprod, hfinal]

private theorem summable_Fk {w : ℂ} (hw : 0 < w.im) (y : ℝ) :
    Summable (fun k => Fk k w y) := by
  have hzpow : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    intro k
    rw [zpow_neg, zpow_natCast]
  have h2k : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).inv_tendsto_atTop
  have hev : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (-(k : ℤ)) ≤ w.im := by
    have hmem : Set.Iic w.im ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds hw
    have h := h2k.eventually hmem
    refine h.mono fun k hk => ?_
    rw [hzpow k]
    exact hk
  refine Summable.of_norm_bounded_eventually_nat summable_exp_neg_Mk_sq ?_
  filter_upwards [hev] with k hk
  exact norm_Fk_le_of_im_ge k hk y

private theorem Fk_differentiableAt (k : ℕ) (y : ℝ) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (fun v => Fk k v y) w := by
  by_cases hy : y = qK k
  · have h0 : (fun v => Fk k v y) = fun _ => (0 : ℂ) := by
      funext v
      simp [Fk, hy]
    rw [h0]
    exact differentiableAt_const (0 : ℂ)
  · have hne : (aK k : ℂ) ^ 2 - w ^ 2 ≠ 0 := aK_sq_sub_sq_ne_zero k hw
    have hpoly : DifferentiableAt ℂ (fun v : ℂ => (aK k : ℂ) ^ 2 - v ^ 2) w := by
      have hsq : DifferentiableAt ℂ (fun v : ℂ => v ^ 2) w :=
        (differentiableAt_id (𝕜 := ℂ) (x := w)).pow 2
      exact (differentiableAt_const ((aK k : ℂ) ^ 2)).sub hsq
    have hinv : DifferentiableAt ℂ (fun v : ℂ => ((aK k : ℂ) ^ 2 - v ^ 2)⁻¹) w :=
      hpoly.inv hne
    have hzpow : DifferentiableAt ℂ (fun v : ℂ => ((aK k : ℂ) ^ 2 - v ^ 2) ^ (-2 : ℤ)) w := by
      have hfun : (fun v : ℂ => ((aK k : ℂ) ^ 2 - v ^ 2) ^ (-2 : ℤ))
          = fun v : ℂ => ((aK k : ℂ) ^ 2 - v ^ 2)⁻¹ * ((aK k : ℂ) ^ 2 - v ^ 2)⁻¹ := by
        funext v
        have h1 : (-2 : ℤ) = -((2 : ℕ) : ℤ) := by norm_num
        rw [h1, zpow_neg, zpow_natCast, sq, mul_inv_rev]
      rw [hfun]
      exact hinv.mul hinv
    have hH : DifferentiableAt ℂ (fun v : ℂ => Hk k v) w := by
      have h1 : DifferentiableAt ℂ
          (fun v : ℂ => -(((aK k : ℂ) ^ 2 - v ^ 2) ^ (-2 : ℤ))) w := hzpow.neg
      exact h1.sub (differentiableAt_const ((Mk k : ℂ)))
    have h1 : DifferentiableAt ℂ
        (fun v : ℂ => ((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) * Hk k v) w :=
      (differentiableAt_const ((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ)).mul hH
    have h2 : DifferentiableAt ℂ
        (fun v : ℂ => Complex.exp (((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) * Hk k v)) w :=
      h1.cexp
    have h3 : DifferentiableAt ℂ
        (fun v : ℂ => ((Real.exp (-(Mk k) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) * Hk k v)) w :=
      (differentiableAt_const ((Real.exp (-(Mk k) ^ 2) : ℝ) : ℂ)).mul h2
    have hfun : (fun v => Fk k v y)
        = fun v : ℂ => ((Real.exp (-(Mk k) ^ 2) : ℝ) : ℂ) *
            Complex.exp (((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) * Hk k v) := by
      funext v
      simp only [Fk, if_neg hy]
    rw [hfun]
    exact h3

private theorem differentiableOn_F (y : ℝ) :
    DifferentiableOn ℂ (fun w => F w y) {w : ℂ | 0 < w.im} := by
  have hFk_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun w => Fk k w y) {w : ℂ | 0 < w.im} := by
    intro k w hw
    exact (Fk_differentiableAt k y hw).differentiableWithinAt
  intro w₀ hw₀
  have hw₀im : (0 : ℝ) < w₀.im := hw₀
  set r₀ : ℝ := w₀.im / 2 with hr₀def
  have hr₀ : (0 : ℝ) < r₀ := by rw [hr₀def]; linarith [hw₀im]
  set V : Set ℂ := {w : ℂ | r₀ < w.im} with hVdef
  have hV : IsOpen V := by
    rw [hVdef]
    exact isOpen_lt continuous_const Complex.continuous_im
  have hw₀V : w₀ ∈ V := by
    rw [hVdef]
    simp only [Set.mem_setOf_eq, hr₀def]
    linarith [hw₀im]
  have hVU : V ⊆ {w : ℂ | 0 < w.im} := by
    intro w hw
    rw [hVdef] at hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    linarith [hr₀]
  have hzpowK : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    intro k
    rw [zpow_neg, zpow_natCast]
  have h2k : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).inv_tendsto_atTop
  have hKex : ∃ K : ℕ, ((2 : ℝ) ^ K)⁻¹ < r₀ := by
    have hmem : Set.Iio r₀ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hr₀
    exact (h2k.eventually hmem).exists
  obtain ⟨K, hK⟩ := hKex
  have hKle : ∀ k : ℕ, K ≤ k → (2 : ℝ) ^ (-(k : ℤ)) ≤ r₀ := by
    intro k hk
    rw [hzpowK k]
    have hp : ((2 : ℝ) ^ K) ≤ ((2 : ℝ) ^ k) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    have hle : ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ K)⁻¹ :=
      inv_anti₀ (by positivity) hp
    linarith
  set u : ℕ → ℝ := fun k =>
    if k < K then
      (if y = qK k then 0 else
        Real.exp (-(Mk k) ^ 2) *
          Real.exp (Real.exp (1 / (y - qK k) ^ 2) * max 0 ((4 * aK k ^ 2 * r₀ ^ 2)⁻¹ - Mk k)))
    else Real.exp (-(Mk k) ^ 2) with hudef
  have hu : Summable u := by
    refine Summable.of_norm_bounded_eventually_nat summable_exp_neg_Mk_sq ?_
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hu_eq : u k = Real.exp (-(Mk k) ^ 2) := by
      rw [hudef]
      simp only [if_neg (not_lt.mpr hk)]
    rw [hu_eq, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
  have hbound : ∀ (k : ℕ) (w : ℂ), w ∈ V → ‖Fk k w y‖ ≤ u k := by
    intro k w hw
    have hwim : r₀ < w.im := hw
    have hwpos : (0 : ℝ) < w.im := lt_trans hr₀ hwim
    by_cases hk : k < K
    · have huk : u k = (if y = qK k then 0 else
          Real.exp (-(Mk k) ^ 2) *
            Real.exp (Real.exp (1 / (y - qK k) ^ 2) *
              max 0 ((4 * aK k ^ 2 * r₀ ^ 2)⁻¹ - Mk k))) := by
        rw [hudef]
        simp only [if_pos hk]
      rw [huk]
      by_cases hy : y = qK k
      · rw [if_pos hy]
        have h0 : Fk k w y = 0 := by simp [Fk, hy]
        rw [h0, norm_zero]
      · rw [if_neg hy]
        have hFk_eq : Fk k w y =
            ((Real.exp (-(Mk k) ^ 2) : ℝ) : ℂ) *
              Complex.exp (((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) * Hk k w) := by
          simp [Fk, hy]
        rw [hFk_eq, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.re_ofReal_mul,
          Real.norm_of_nonneg (le_of_lt (Real.exp_pos (-(Mk k) ^ 2)))]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
        have hA := re_Hk_le k hwpos
        have hA2 : (0 : ℝ) < aK k ^ 2 := by
          have := aK_pos k
          positivity
        have hden : (0 : ℝ) < 4 * aK k ^ 2 * r₀ ^ 2 := by positivity
        have hsq : 4 * aK k ^ 2 * r₀ ^ 2 ≤ 4 * aK k ^ 2 * w.im ^ 2 := by
          have h1 : r₀ ^ 2 ≤ w.im ^ 2 := by nlinarith [hr₀, hwim]
          nlinarith [h1, hA2]
        have hinv := inv_anti₀ hden hsq
        have hmax : (4 * aK k ^ 2 * r₀ ^ 2)⁻¹ - Mk k ≤
            max 0 ((4 * aK k ^ 2 * r₀ ^ 2)⁻¹ - Mk k) :=
          le_max_right 0 ((4 * aK k ^ 2 * r₀ ^ 2)⁻¹ - Mk k)
        linarith [hA, hinv, hmax]
    · have huk : u k = Real.exp (-(Mk k) ^ 2) := by
        rw [hudef]
        simp only [if_neg hk]
      rw [huk]
      have hle : (2 : ℝ) ^ (-(k : ℤ)) ≤ w.im := by
        have h1 := hKle k (Nat.le_of_not_lt hk)
        linarith
      exact norm_Fk_le_of_im_ge k hle y
  have hVdiff : DifferentiableOn ℂ (fun w => F w y) V :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun k => (hFk_diff k).mono hVU) hV hbound
  exact (hVdiff.differentiableAt (hV.mem_nhds hw₀V)).differentiableWithinAt

private theorem Hk_I_mul_real (k : ℕ) (τ : ℝ) :
    Hk k (Complex.I * (τ : ℂ)) = ((-((aK k ^ 2 + τ ^ 2) ^ (-2 : ℤ)) - Mk k : ℝ) : ℂ) := by
  unfold Hk
  have hsq : (aK k : ℂ) ^ 2 - (Complex.I * (τ : ℂ)) ^ 2 = ((aK k ^ 2 + τ ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hsq, ← Complex.ofReal_zpow, ← Complex.ofReal_neg, ← Complex.ofReal_sub]

private theorem F_I_mul_even (τ y : ℝ) :
    F (Complex.I * ((-τ : ℝ) : ℂ)) y = F (Complex.I * (τ : ℂ)) y := by
  unfold F
  refine tsum_congr fun k => ?_
  unfold Fk
  have hkey : Hk k (Complex.I * ((-τ : ℝ) : ℂ)) = Hk k (Complex.I * (τ : ℂ)) := by
    rw [Hk_I_mul_real k (-τ), Hk_I_mul_real k τ, show (-τ) ^ 2 = τ ^ 2 by ring]
  by_cases hy : y = qK k
  · rw [if_pos hy, if_pos hy]
  · rw [if_neg hy, if_neg hy, hkey]

private theorem norm_Fk_I_mul_le (k : ℕ) (τ y : ℝ) :
    ‖Fk k (Complex.I * (τ : ℂ)) y‖ ≤ Real.exp (-(Mk k) ^ 2) := by
  unfold Fk
  by_cases hy : y = qK k
  · rw [if_pos hy, norm_zero]
    exact le_of_lt (Real.exp_pos _)
  · rw [if_neg hy, norm_mul]
    have hnorm_first : ‖((Real.exp (-(Mk k) ^ 2) : ℝ) : ℂ)‖ = Real.exp (-(Mk k) ^ 2) := by
      rw [Complex.norm_real]
      exact abs_of_pos (Real.exp_pos _)
    rw [hnorm_first]
    have hnorm_second :
        ‖Complex.exp (((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) *
          Hk k (Complex.I * (τ : ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : ((((Real.exp (1 / (y - qK k) ^ 2) : ℝ) : ℂ) *
          Hk k (Complex.I * (τ : ℂ)))).re
          = Real.exp (1 / (y - qK k) ^ 2) * (Hk k (Complex.I * (τ : ℂ))).re :=
        Complex.re_ofReal_mul _ _
      rw [hre]
      have hH : (Hk k (Complex.I * (τ : ℂ))).re =
          -((aK k ^ 2 + τ ^ 2) ^ (-2 : ℤ)) - Mk k := by
        rw [Hk_I_mul_real k τ]
        exact Complex.ofReal_re _
      rw [hH]
      have hbase : (0 : ℝ) < aK k ^ 2 + τ ^ 2 := by
        have ha := aK_pos k
        positivity
      have hz : (0 : ℝ) ≤ (aK k ^ 2 + τ ^ 2) ^ (-2 : ℤ) := le_of_lt (zpow_pos hbase _)
      have hMk := Mk_pos k
      have hle : -((aK k ^ 2 + τ ^ 2) ^ (-2 : ℤ)) - Mk k ≤ 0 := by linarith
      have hpos : (0 : ℝ) < Real.exp (1 / (y - qK k) ^ 2) := Real.exp_pos _
      have hle0 : Real.exp (1 / (y - qK k) ^ 2) *
          (-((aK k ^ 2 + τ ^ 2) ^ (-2 : ℤ)) - Mk k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hle
      have hexp := Real.exp_le_exp.mpr hle0
      rwa [Real.exp_zero] at hexp
    have hpos := Real.exp_pos (-(Mk k) ^ 2)
    nlinarith [hnorm_second, hpos]

private theorem summable_Fk_I_mul (τ y : ℝ) :
    Summable (fun k => Fk k (Complex.I * (τ : ℂ)) y) :=
  Summable.of_norm_bounded summable_exp_neg_Mk_sq (fun k => norm_Fk_I_mul_le k τ y)

private theorem norm_F_I_mul_lt (τ y : ℝ) : ‖F (Complex.I * (τ : ℂ)) y‖ < 1 / 50 := by
  unfold F
  calc ‖∑' k, Fk k (Complex.I * (τ : ℂ)) y‖
      ≤ ∑' k, ‖Fk k (Complex.I * (τ : ℂ)) y‖ :=
        norm_tsum_le_tsum_norm (summable_Fk_I_mul τ y).norm
    _ ≤ ∑' k, Real.exp (-(Mk k) ^ 2) :=
        Summable.tsum_le_tsum (fun k => norm_Fk_I_mul_le k τ y)
          (summable_Fk_I_mul τ y).norm summable_exp_neg_Mk_sq
    _ < 1 / 50 := tsum_exp_neg_Mk_sq_lt

private theorem one_add_F_I_mul_bounds (τ y : ℝ) :
    (1 / 2 : ℝ) ≤ ‖1 + F (Complex.I * (τ : ℂ)) y‖ ∧
      ‖1 + F (Complex.I * (τ : ℂ)) y‖ ≤ 3 / 2 := by
  have hlt := norm_F_I_mul_lt τ y
  constructor
  · have h1 : ‖((1 : ℂ) + F (Complex.I * (τ : ℂ)) y) - F (Complex.I * (τ : ℂ)) y‖ ≤
        ‖(1 : ℂ) + F (Complex.I * (τ : ℂ)) y‖ + ‖F (Complex.I * (τ : ℂ)) y‖ :=
      norm_sub_le _ _
    have h2 : ((1 : ℂ) + F (Complex.I * (τ : ℂ)) y) - F (Complex.I * (τ : ℂ)) y = 1 := by
      ring
    rw [h2, norm_one] at h1
    linarith
  · have h1 := norm_add_le (1 : ℂ) (F (Complex.I * (τ : ℂ)) y)
    rw [norm_one] at h1
    linarith

private theorem re_Hk_neg_re (k : ℕ) (t r : ℝ) :
    (Hk k ((-(t : ℂ)) + Complex.I * (r : ℂ))).re =
      (Hk k ((t : ℂ) + Complex.I * (r : ℂ))).re := by
  set z1 : ℂ := (aK k : ℂ) ^ 2 - ((t : ℂ) + Complex.I * (r : ℂ)) ^ 2 with hz1
  set z2 : ℂ := (aK k : ℂ) ^ 2 - ((-(t : ℂ)) + Complex.I * (r : ℂ)) ^ 2 with hz2
  have hre : z2.re = z1.re := by
    rw [hz1, hz2]
    simp [Complex.sub_re, pow_two, Complex.mul_re, Complex.add_re]
  have him : z2.im = -z1.im := by
    rw [hz1, hz2]
    simp [Complex.sub_im, pow_two, Complex.mul_im, Complex.add_im]
    ring
  have hzpow : ∀ z : ℂ, z ^ (-2 : ℤ) = (z⁻¹) ^ 2 := by
    intro z
    have h1 : (-2 : ℤ) = -((2 : ℕ) : ℤ) := by norm_num
    rw [h1, zpow_neg, zpow_natCast, inv_pow]
  have hre_sq : ∀ z : ℂ, ((z⁻¹) ^ 2).re = (z⁻¹).re ^ 2 - (z⁻¹).im ^ 2 := by
    intro z
    simp only [pow_two, Complex.mul_re]
  have hformula : ∀ z : ℂ, (z ^ (-2 : ℤ)).re =
      (z.re ^ 2 - z.im ^ 2) / (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    intro z
    rw [hzpow z, hre_sq z, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    have h1 : z.re * z.re + z.im * z.im = z.re ^ 2 + z.im ^ 2 := by ring
    rw [h1]
    simp only [div_eq_mul_inv]
    rw [← inv_pow]
    ring
  have hH1 : (Hk k ((t : ℂ) + Complex.I * (r : ℂ))).re =
      -((z1 ^ (-2 : ℤ)).re) - Mk k := by
    unfold Hk
    rw [← hz1]
    simp
  have hH2 : (Hk k ((-(t : ℂ)) + Complex.I * (r : ℂ))).re =
      -((z2 ^ (-2 : ℤ)).re) - Mk k := by
    unfold Hk
    rw [← hz2]
    simp
  rw [hH1, hH2, hformula z1, hformula z2, hre, him]
  ring

private theorem re_Hk_regime3 (k : ℕ) {w : ℂ} (hr0 : 0 < w.im) (hr : w.im < etaK k)
    (ht : |(|w.re|) - aK k| < w.im / 4) : Mk k < (Hk k w).re := by
  set t : ℝ := |w.re| with htdef
  set r : ℝ := w.im with hrdef
  set a : ℝ := aK k with hadef
  have ha : 0 < a := by rw [hadef]; exact aK_pos k
  have hrpos : 0 < r := by rw [hrdef]; exact hr0
  have hHk : (Hk k w).re = (Hk k ((t : ℂ) + Complex.I * (r : ℂ))).re := by
    have hw : w = (w.re : ℂ) + Complex.I * (w.im : ℂ) := by
      rw [mul_comm Complex.I (w.im : ℂ)]
      exact (Complex.re_add_im w).symm
    rw [hw, ← hrdef]
    by_cases hre0 : 0 ≤ w.re
    · have htval : t = w.re := by rw [htdef]; exact abs_of_nonneg hre0
      rw [htval]
    · have htval : t = -w.re := by rw [htdef]; exact abs_of_neg (not_le.mp hre0)
      have hw_eq : w.re = -t := by linarith
      rw [hw_eq, show ((-t : ℝ) : ℂ) = -(t : ℂ) by push_cast; ring]
      exact re_Hk_neg_re k t r
  have ht' : |t - a| < r / 4 := by
    rw [htdef, hadef, hrdef]
    exact ht
  have hr_a : r < a / 8 := by
    rw [hrdef, hadef]
    exact lt_of_lt_of_le hr (min_le_left _ _)
  have hr_sq : r ^ 2 < (3 / 25 : ℝ) / (2 * 4 ^ k + 2 ^ (k + 2) * a ^ 2 + 1) := by
    have h1 : r < Real.sqrt ((3 / 25 : ℝ) / (2 * 4 ^ k + 2 ^ (k + 2) * a ^ 2 + 1)) := by
      rw [hrdef, hadef]
      exact lt_of_lt_of_le hr (min_le_right _ _)
    have hsq : r ^ 2 <
        (Real.sqrt ((3 / 25 : ℝ) / (2 * 4 ^ k + 2 ^ (k + 2) * a ^ 2 + 1))) ^ 2 :=
      pow_lt_pow_left₀ h1 hrpos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hsq
  set z : ℂ := (a : ℂ) ^ 2 - ((t : ℂ) + Complex.I * (r : ℂ)) ^ 2 with hz
  set u : ℝ := z.re with hudef
  set v : ℝ := z.im with hvdef
  have hu : u = a ^ 2 - t ^ 2 + r ^ 2 := by
    rw [hudef, hz]
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, pow_two]
    ring
  have hv : v = -(2 * t * r) := by
    rw [hvdef, hz]
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, pow_two]
    ring
  have hformula0 : ∀ z0 : ℂ, (z0 ^ (-2 : ℤ)).re =
      (z0.re ^ 2 - z0.im ^ 2) / (z0.re ^ 2 + z0.im ^ 2) ^ 2 := by
    intro z0
    have hzpow : z0 ^ (-2 : ℤ) = (z0⁻¹) ^ 2 := by
      have h1 : (-2 : ℤ) = -((2 : ℕ) : ℤ) := by norm_num
      rw [h1, zpow_neg, zpow_natCast, inv_pow]
    have hre_sq : ((z0⁻¹) ^ 2).re = (z0⁻¹).re ^ 2 - (z0⁻¹).im ^ 2 := by
      simp only [pow_two, Complex.mul_re]
    rw [hzpow, hre_sq, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    have h1 : z0.re * z0.re + z0.im * z0.im = z0.re ^ 2 + z0.im ^ 2 := by ring
    rw [h1]
    simp only [div_eq_mul_inv]
    rw [← inv_pow]
    ring
  have hformula : ∀ z0 : ℂ, -((z0 ^ (-2 : ℤ)).re) =
      (z0.im ^ 2 - z0.re ^ 2) / (z0.re ^ 2 + z0.im ^ 2) ^ 2 := by
    intro z0
    rw [hformula0 z0]
    ring
  have hHform : (Hk k ((t : ℂ) + Complex.I * (r : ℂ))).re =
      (v ^ 2 - u ^ 2) / (u ^ 2 + v ^ 2) ^ 2 - Mk k := by
    have h1 : (Hk k ((t : ℂ) + Complex.I * (r : ℂ))).re = -((z ^ (-2 : ℤ)).re) - Mk k := by
      unfold Hk
      rw [← hz]
      simp
    rw [h1, hformula z, ← hudef, ← hvdef]
  have ht'' := abs_lt.mp ht'
  have ha_sub_lo : -(r / 4) < a - t := by linarith [ht''.2]
  have ha_sub_hi : a - t < r / 4 := by linarith [ht''.1]
  have hsum_pos : 0 < a + t := by linarith [ht''.1, hr_a, ha]
  have hsum_ub : a + t < 9 / 4 * a := by linarith [ht''.2, hr_a, ha]
  have hprod_eq : (a - t) * (a + t) = a ^ 2 - t ^ 2 := by ring
  have hhigh : a ^ 2 - t ^ 2 < 9 / 16 * a * r := by
    have h1 : (a - t) * (a + t) < (r / 4) * (a + t) :=
      mul_lt_mul_of_pos_right ha_sub_hi hsum_pos
    have h2 : (r / 4) * (a + t) < (r / 4) * (9 / 4 * a) :=
      mul_lt_mul_of_pos_left hsum_ub (by positivity)
    linarith [hprod_eq, h1, h2]
  have hlow : -(9 / 16 * a * r) < a ^ 2 - t ^ 2 := by
    have h1 : -(r / 4) * (a + t) < (a - t) * (a + t) :=
      mul_lt_mul_of_pos_right ha_sub_lo hsum_pos
    have h2 : (r / 4) * (a + t) < (r / 4) * (9 / 4 * a) :=
      mul_lt_mul_of_pos_left hsum_ub (by positivity)
    linarith [hprod_eq, h1, h2]
  have hr2_ub : r ^ 2 < a / 8 * r := by
    rw [sq]
    exact mul_lt_mul_of_pos_right hr_a hrpos
  have hr2_pos : 0 < r ^ 2 := pow_pos hrpos 2
  have hub : u < 11 / 16 * a * r := by rw [hu]; linarith
  have hlb : -(11 / 16 * a * r) < u := by rw [hu]; linarith
  have hcpos : (0 : ℝ) < 11 / 16 * a * r := by positivity
  have hu_sq : u ^ 2 < 121 / 256 * a ^ 2 * r ^ 2 := by
    have habs : |u| < |11 / 16 * a * r| := by
      rw [abs_of_pos hcpos]
      exact abs_lt.mpr ⟨hlb, hub⟩
    have hsq : u ^ 2 < (11 / 16 * a * r) ^ 2 := sq_lt_sq.mpr habs
    have heq : (11 / 16 * a * r) ^ 2 = 121 / 256 * a ^ 2 * r ^ 2 := by ring
    rwa [heq] at hsq
  have ht_lb : 31 / 32 * a < t := by linarith [ht''.1, hr_a]
  have ht_ub : t < 33 / 32 * a := by linarith [ht''.2, hr_a]
  have hv_lb : 31 / 16 * a * r < 2 * t * r := by
    have h1 : 31 / 32 * a * (2 * r) < t * (2 * r) :=
      mul_lt_mul_of_pos_right ht_lb (by linarith)
    linarith
  have hv_ub : 2 * t * r < 33 / 16 * a * r := by
    have h1 : t * (2 * r) < 33 / 32 * a * (2 * r) :=
      mul_lt_mul_of_pos_right ht_ub (by linarith)
    linarith
  have hc1 : (0 : ℝ) < 31 / 16 * a * r := by positivity
  have hv_sq_low : 961 / 256 * a ^ 2 * r ^ 2 < v ^ 2 := by
    have h1 : 31 / 16 * a * r < -v := by rw [hv]; linarith
    have hsq : (31 / 16 * a * r) ^ 2 < (-v) ^ 2 :=
      pow_lt_pow_left₀ h1 hc1.le (by norm_num : 2 ≠ 0)
    have hv2 : v ^ 2 = (-v) ^ 2 := by ring
    have heq : (31 / 16 * a * r) ^ 2 = 961 / 256 * a ^ 2 * r ^ 2 := by ring
    rw [hv2]
    linarith [hsq, heq]
  have hv_sq_high : v ^ 2 < 1089 / 256 * a ^ 2 * r ^ 2 := by
    have hc2 : (0 : ℝ) < 2 * t * r := lt_trans hc1 hv_lb
    have hsq : (2 * t * r) ^ 2 < (33 / 16 * a * r) ^ 2 :=
      pow_lt_pow_left₀ hv_ub hc2.le (by norm_num : 2 ≠ 0)
    have hv2 : v ^ 2 = (2 * t * r) ^ 2 := by rw [hv]; ring
    have heq : (33 / 16 * a * r) ^ 2 = 1089 / 256 * a ^ 2 * r ^ 2 := by ring
    rw [hv2]
    linarith [hsq, heq]
  have hdiff : 3 * a ^ 2 * r ^ 2 < v ^ 2 - u ^ 2 := by
    linarith [hv_sq_low, hu_sq]
  have hden : (0 : ℝ) < u ^ 2 + v ^ 2 := by
    have h1 : (0 : ℝ) < 961 / 256 * a ^ 2 * r ^ 2 := by positivity
    linarith [hv_sq_low, sq_nonneg u]
  have hsum_ub' : u ^ 2 + v ^ 2 < 5 * a ^ 2 * r ^ 2 := by
    linarith [hu_sq, hv_sq_high]
  have hden_sq : (u ^ 2 + v ^ 2) ^ 2 < 25 * a ^ 4 * r ^ 4 := by
    have h1 : (u ^ 2 + v ^ 2) ^ 2 < (5 * a ^ 2 * r ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hsum_ub' hden.le (by norm_num : 2 ≠ 0)
    have heq : (5 * a ^ 2 * r ^ 2) ^ 2 = 25 * a ^ 4 * r ^ 4 := by ring
    rwa [heq] at h1
  have hDpos : (0 : ℝ) < 25 * a ^ 2 * r ^ 2 := by positivity
  have hratio : 3 / (25 * a ^ 2 * r ^ 2) < (v ^ 2 - u ^ 2) / (u ^ 2 + v ^ 2) ^ 2 := by
    have hB : (0 : ℝ) < (u ^ 2 + v ^ 2) ^ 2 := pow_pos hden 2
    rw [lt_div_iff₀ hB, div_mul_eq_mul_div, div_lt_iff₀ hDpos]
    have h1 : 3 * (u ^ 2 + v ^ 2) ^ 2 < 3 * (25 * a ^ 4 * r ^ 4) := by linarith [hden_sq]
    have h2 : 3 * (25 * a ^ 4 * r ^ 4) = (3 * a ^ 2 * r ^ 2) * (25 * a ^ 2 * r ^ 2) := by ring
    have h3 : (3 * a ^ 2 * r ^ 2) * (25 * a ^ 2 * r ^ 2) <
        (v ^ 2 - u ^ 2) * (25 * a ^ 2 * r ^ 2) :=
      mul_lt_mul_of_pos_right hdiff hDpos
    linarith
  have hMk_le : 2 * Mk k < 3 / (25 * a ^ 2 * r ^ 2) := by
    rw [lt_div_iff₀ hDpos]
    have hA : a ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
    have hdiv : ((4 : ℝ) ^ k / a ^ 2) * a ^ 2 = (4 : ℝ) ^ k := div_mul_cancel₀ _ hA
    have h2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]
      ring
    have hkey : 2 * Mk k * (25 * a ^ 2 * r ^ 2) =
        25 * r ^ 2 * (2 * 4 ^ k + 2 ^ (k + 2) * a ^ 2) := by
      unfold Mk
      rw [← hadef, h2]
      calc 2 * ((4 : ℝ) ^ k / a ^ 2 + (2 : ℝ) ^ (k + 1)) * (25 * a ^ 2 * r ^ 2)
          = 50 * r ^ 2 * (((4 : ℝ) ^ k / a ^ 2) * a ^ 2) +
              25 * r ^ 2 * (2 * (2 : ℝ) ^ (k + 1) * a ^ 2) := by ring
        _ = 25 * r ^ 2 * (2 * (4 : ℝ) ^ k + 2 * (2 : ℝ) ^ (k + 1) * a ^ 2) := by
              rw [hdiv]; ring
    rw [hkey]
    have hdenpos : (0 : ℝ) < 2 * 4 ^ k + 2 ^ (k + 2) * a ^ 2 + 1 := by positivity
    have hmul : r ^ 2 * (2 * 4 ^ k + 2 ^ (k + 2) * a ^ 2 + 1) < 3 / 25 :=
      (lt_div_iff₀ hdenpos).mp hr_sq
    have h1 : 25 * r ^ 2 * (2 * 4 ^ k + 2 ^ (k + 2) * a ^ 2) <
        25 * r ^ 2 * (2 * 4 ^ k + 2 ^ (k + 2) * a ^ 2 + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2' : 25 * r ^ 2 * (2 * 4 ^ k + 2 ^ (k + 2) * a ^ 2 + 1) < 25 * (3 / 25) := by
      have := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 25)
      linarith
    linarith
  rw [hHk, hHform]
  linarith [hratio, hMk_le]

private theorem norm_Fk_regime3 (k : ℕ) {w : ℂ} (hr0 : 0 < w.im) (hr : w.im < etaK k)
    (ht : |(|w.re|) - aK k| < w.im / 4) {y : ℝ} (hy : y ≠ qK k) :
    Real.exp (-(Mk k) ^ 2) * Real.exp (Mk k * Real.exp (1 / (y - qK k) ^ 2)) ≤
      ‖Fk k w y‖ := by
  unfold Fk
  rw [if_neg hy, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.re_ofReal_mul,
    Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
  apply Real.exp_le_exp.mpr
  have hre := (re_Hk_regime3 k hr0 hr ht).le
  have hexp_pos : 0 ≤ Real.exp (1 / (y - qK k) ^ 2) := le_of_lt (Real.exp_pos _)
  have hmul := mul_le_mul_of_nonneg_left hre hexp_pos
  linarith

/-! ### Milestone M4a part 1: flat weights and derivatives -/

private def Ak (k : ℕ) (τ : ℝ) : ℝ :=
  -((aK k ^ 2 + τ ^ 2) ^ (-2 : ℤ)) - Mk k

private def gReal (k : ℕ) (τ y : ℝ) : ℝ :=
  if y = qK k then 0
  else Real.exp (-(Mk k) ^ 2) * Real.exp (Real.exp (1 / (y - qK k) ^ 2) * Ak k τ)

private theorem Fk_I_mul_eq (k : ℕ) (τ y : ℝ) :
    Fk k (Complex.I * (τ : ℂ)) y = ((gReal k τ y : ℝ) : ℂ) := by
  unfold Fk gReal
  by_cases hy : y = qK k
  · rw [if_pos hy, if_pos hy, Complex.ofReal_zero]
  · rw [if_neg hy, if_neg hy, Hk_I_mul_real k τ]
    simp only [Ak]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private theorem two_le_Mk (k : ℕ) : (2 : ℝ) ≤ Mk k := by
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega)
    simpa using h
  have h2 : (2 : ℝ) ^ (k + 1) ≤ Mk k := two_pow_le_Mk k
  linarith

private theorem Ak_le_neg_two (k : ℕ) (τ : ℝ) : Ak k τ ≤ -2 := by
  have hbase : (0 : ℝ) < aK k ^ 2 + τ ^ 2 := by
    have := aK_pos k
    positivity
  have hz : (0 : ℝ) ≤ (aK k ^ 2 + τ ^ 2) ^ (-2 : ℤ) := le_of_lt (zpow_pos hbase _)
  have hMk : (2 : ℝ) ≤ Mk k := two_le_Mk k
  rw [Ak]
  linarith

private theorem inv_aK_le_Mk (k : ℕ) : (aK k)⁻¹ ≤ Mk k := by
  have ha := aK_pos k
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hMk : Mk k = (4 : ℝ) ^ k / aK k ^ 2 + (2 : ℝ) ^ (k + 1) := rfl
  have key : (1 : ℝ) ≤ Mk k * aK k := by
    rw [hMk, add_mul]
    by_cases hc : aK k ≤ (4 : ℝ) ^ k
    · have hdiv : (1 : ℝ) ≤ (4 : ℝ) ^ k / aK k := (le_div_iff₀ ha).mpr (by linarith)
      have hid : (4 : ℝ) ^ k / aK k ^ 2 * aK k = (4 : ℝ) ^ k / aK k := by
        field_simp
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k / aK k ^ 2 * aK k := by
        rw [hid]
        exact hdiv
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * aK k := by positivity
      linarith
    · have hc2 : (4 : ℝ) ^ k < aK k := lt_of_not_ge hc
      have ha1 : (1 : ℝ) ≤ aK k := by linarith
      have h1 : (1 : ℝ) * 1 ≤ (2 : ℝ) ^ (k + 1) * aK k :=
        mul_le_mul h2 ha1 (by norm_num) (by linarith)
      have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * aK k := by linarith
      have hnonneg : (0 : ℝ) ≤ (4 : ℝ) ^ k / aK k ^ 2 * aK k := by positivity
      linarith
  rw [inv_eq_one_div]
  exact (div_le_iff₀ ha).mpr (by linarith [key, mul_comm (Mk k) (aK k)])

private theorem pow_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * Real.exp (-x) ≤ x ^ n / (1 + x) := by
  have h1 : (1 : ℝ) + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith) h1
  calc x ^ n * Real.exp (-x) = x ^ n * (Real.exp x)⁻¹ := by rw [Real.exp_neg]
    _ ≤ x ^ n * (1 + x)⁻¹ := mul_le_mul_of_nonneg_left h2 (pow_nonneg hx n)
    _ = x ^ n / (1 + x) := by rw [div_eq_mul_inv]

private theorem flat_weight_bound {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-(1 / δ ^ 2)) ≤ δ ^ 2 / (1 + δ ^ 2) := by
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = Real.exp (1 / δ ^ 2) := ⟨_, rfl⟩
  have hstep1 : (0 : ℝ) < 1 + 1 / δ ^ 2 := by positivity
  have hstep2 : (1 : ℝ) + 1 / δ ^ 2 ≤ v := by
    rw [hvdef]
    linarith [Real.add_one_le_exp (1 / δ ^ 2)]
  have hstep3 : v⁻¹ ≤ (1 + 1 / δ ^ 2)⁻¹ := inv_anti₀ hstep1 hstep2
  have hexp : Real.exp (-(1 / δ ^ 2)) = v⁻¹ := by
    rw [hvdef, Real.exp_neg]
  rw [hexp]
  refine hstep3.trans (le_of_eq ?_)
  field_simp
  ring

private theorem hasFDerivAt_zero_of_flat (h : ℝ × ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) (q : ℝ)
    (hzero : ∀ x : ℝ, h (x, q) = 0)
    (hflat : ∀ x y : ℝ, |h (x, y)| ≤ c * Real.exp (-(1 / (y - q) ^ 2))) (τ : ℝ) :
    HasFDerivAt h (0 : (ℝ × ℝ) →L[ℝ] ℝ) (τ, q) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c' hc'
  rw [Metric.eventually_nhds_iff]
  have hc1 : (0 : ℝ) < c + 1 := by linarith
  have hδpos : (0 : ℝ) < c' / (c + 1) / 2 := by positivity
  refine ⟨min 1 (c' / (c + 1) / 2), lt_min one_pos hδpos, ?_⟩
  intro u hu
  rw [dist_zero_right] at hu
  have hu1 : ‖u‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u‖ < c' / (c + 1) / 2 := lt_of_lt_of_le hu (min_le_right _ _)
  have hclos : c * ‖u‖ ≤ c' := by
    have hstep : ‖u‖ ≤ c' / (c + 1) := by
      have hhalf : (0 : ℝ) ≤ c' / (c + 1) := by positivity
      linarith
    have h2' : c * ‖u‖ ≤ c * (c' / (c + 1)) := mul_le_mul_of_nonneg_left hstep hc
    have h3' : c * (c' / (c + 1)) ≤ c' := by
      have hratio : c / (c + 1) ≤ 1 := by
        rw [div_le_one hc1]
        linarith
      calc c * (c' / (c + 1)) = c' * (c / (c + 1)) := by field_simp
        _ ≤ c' * 1 := mul_le_mul_of_nonneg_left hratio (le_of_lt hc')
        _ = c' := mul_one c'
    linarith
  have hle : |u.2| ≤ ‖u‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using le_max_right ‖u.1‖ ‖u.2‖
  have hpt : (τ, q) + u = (τ + u.1, q + u.2) := rfl
  have hval : h ((τ, q) + u) - h (τ, q) - (0 : (ℝ × ℝ) →L[ℝ] ℝ) u
      = h (τ + u.1, q + u.2) := by
    rw [hpt, zero_apply, hzero τ, sub_zero, sub_zero]
  rw [hval]
  by_cases hu0 : u.2 = 0
  · have hq : q + u.2 = q := by rw [hu0]; ring
    rw [hq, hzero (τ + u.1), Real.norm_eq_abs, abs_zero]
    positivity
  · have habs : 0 < |u.2| := abs_pos.mpr hu0
    have harg : (q + u.2 - q) ^ 2 = |u.2| ^ 2 := by
      rw [sq_abs]
      ring
    have hb : |h (τ + u.1, q + u.2)| ≤ c * Real.exp (-(1 / |u.2| ^ 2)) := by
      have h0 := hflat (τ + u.1) (q + u.2)
      rwa [harg] at h0
    have hexp : Real.exp (-(1 / |u.2| ^ 2)) ≤ |u.2| ^ 2 := by
      have hfw := flat_weight_bound habs
      have hlt : |u.2| ^ 2 / (1 + |u.2| ^ 2) ≤ |u.2| ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg |u.2|, mul_nonneg (sq_nonneg |u.2|) (sq_nonneg |u.2|)]
      linarith
    have hb2 : |h (τ + u.1, q + u.2)| ≤ c * |u.2| ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hexp hc
      linarith
    have hb3 : |u.2| ^ 2 ≤ ‖u‖ * ‖u‖ := by
      have h1 : |u.2| * |u.2| ≤ ‖u‖ * ‖u‖ :=
        mul_le_mul hle hle (abs_nonneg _) (norm_nonneg _)
      calc |u.2| ^ 2 = |u.2| * |u.2| := by ring
        _ ≤ ‖u‖ * ‖u‖ := h1
    have hb4 : c * |u.2| ^ 2 ≤ c' * ‖u‖ := by
      calc c * |u.2| ^ 2 ≤ c * (‖u‖ * ‖u‖) := mul_le_mul_of_nonneg_left hb3 hc
        _ = (c * ‖u‖) * ‖u‖ := by ring
        _ ≤ c' * ‖u‖ := mul_le_mul_of_nonneg_right hclos (norm_nonneg u)
    rw [Real.norm_eq_abs]
    linarith

/-! ### Milestone M4a-2a: rational terms and their regularity -/

private def ratTerm (a : ℝ) (p q : ℕ) (τ : ℝ) : ℝ :=
  τ ^ p / (a ^ 2 + τ ^ 2) ^ q

private theorem contDiff_ratTerm {a : ℝ} (ha : a ≠ 0) (p q : ℕ) :
    ContDiff ℝ ⊤ (fun τ : ℝ => ratTerm a p q τ) := by
  have hne : ∀ τ : ℝ, (a ^ 2 + τ ^ 2) ^ q ≠ 0 := by
    intro τ
    have h1 : 0 < a ^ 2 := by
      rcases lt_or_gt_of_ne ha with h | h <;> nlinarith
    exact pow_ne_zero q (by nlinarith [sq_nonneg τ])
  have hnum : ContDiff ℝ ⊤ (fun τ : ℝ => τ ^ p) := contDiff_id.pow p
  have hden : ContDiff ℝ ⊤ (fun τ : ℝ => (a ^ 2 + τ ^ 2) ^ q) := by
    have h0 : ContDiff ℝ ⊤ (fun _ : ℝ => a ^ 2) := contDiff_const
    exact (h0.add (contDiff_id.pow 2)).pow q
  exact hnum.div hden hne

private theorem hasDerivAt_ratTerm {a : ℝ} (ha : a ≠ 0) (p q : ℕ) (τ : ℝ) :
    HasDerivAt (fun y : ℝ => ratTerm a p q y)
      (↑p * ratTerm a (p - 1) q τ - 2 * ↑q * ratTerm a (p + 1) (q + 1) τ) τ := by
  have hAne : a ^ 2 + τ ^ 2 ≠ 0 := by
    have h1 : 0 < a ^ 2 := by
      rcases lt_or_gt_of_ne ha with h | h <;> nlinarith
    nlinarith [sq_nonneg τ]
  have hf : HasDerivAt (fun y : ℝ => y ^ p) (↑p * τ ^ (p - 1)) τ := hasDerivAt_pow p τ
  have hg1 : HasDerivAt (fun y : ℝ => a ^ 2 + y ^ 2) (2 * τ) τ := by
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (↑2 * τ ^ (2 - 1)) τ := hasDerivAt_pow 2 τ
    have h3 : HasDerivAt (fun y : ℝ => a ^ 2 + y ^ 2) (0 + ↑2 * τ ^ (2 - 1)) τ :=
      (hasDerivAt_const τ (a ^ 2)).add h2
    have h4 : (0 : ℝ) + ↑2 * τ ^ (2 - 1) = 2 * τ := by norm_num
    rw [h4] at h3
    exact h3
  have hg : HasDerivAt (fun y : ℝ => (a ^ 2 + y ^ 2) ^ q)
      ((q : ℝ) * (a ^ 2 + τ ^ 2) ^ (q - 1) * (2 * τ)) τ := hg1.pow q
  have hd := hf.div hg (pow_ne_zero q hAne)
  have key : (↑p * τ ^ (p - 1) * (a ^ 2 + τ ^ 2) ^ q -
        τ ^ p * (↑q * (a ^ 2 + τ ^ 2) ^ (q - 1) * (2 * τ))) /
        ((a ^ 2 + τ ^ 2) ^ q) ^ 2 =
      ↑p * ratTerm a (p - 1) q τ - 2 * ↑q * ratTerm a (p + 1) (q + 1) τ := by
    rcases p with _ | m <;> rcases q with _ | n
    all_goals
      simp only [ratTerm, Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_sub,
        Nat.zero_sub, Nat.succ_sub_one, pow_succ]
    all_goals field_simp
    all_goals ring
  rw [key] at hd
  exact hd

private theorem abs_ratTerm_le {a : ℝ} (ha : 1 ≤ a) {p q : ℕ} (hpq : p ≤ 2 * q) (τ : ℝ) :
    |ratTerm a p q τ| ≤ 1 := by
  have hA : 0 < a ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg τ]
  have hden : 0 < (a ^ 2 + τ ^ 2) ^ q := pow_pos hA q
  rw [ratTerm, abs_div, abs_pow, abs_of_pos hden, div_le_one hden]
  by_cases h : |τ| ≤ 1
  · calc |τ| ^ p ≤ 1 ^ p := pow_le_pow_left₀ (abs_nonneg τ) h p
      _ = 1 := one_pow p
      _ ≤ (a ^ 2 + τ ^ 2) ^ q := one_le_pow₀ (by nlinarith [sq_nonneg τ])
  · have h1 : 1 ≤ |τ| := le_of_not_ge h
    have hstep : |τ| ^ p ≤ |τ| ^ (2 * q) := pow_le_pow_right₀ h1 hpq
    have heq : |τ| ^ (2 * q) = (τ ^ 2) ^ q := by
      rw [pow_mul, sq_abs]
    have hsq : (τ ^ 2) ^ q ≤ (a ^ 2 + τ ^ 2) ^ q :=
      pow_le_pow_left₀ (sq_nonneg τ) (by nlinarith [sq_nonneg τ]) q
    linarith

/-! ### Milestone M4a-2b: exponential-type derivative bounds -/

private theorem abs_ratTerm_le_inv_pow {a : ℝ} (ha : 0 < a) {p q : ℕ} (hpq : p ≤ 2 * q)
    (τ : ℝ) : |ratTerm a p q τ| ≤ (a⁻¹) ^ (2 * q - p) := by
  have hA : (0 : ℝ) < a ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg τ]
  have hden : (0 : ℝ) < (a ^ 2 + τ ^ 2) ^ q := pow_pos hA q
  have hapos : (0 : ℝ) < a ^ (2 * q - p) := pow_pos ha _
  have h1 : (τ ^ 2) ^ p ≤ (a ^ 2 + τ ^ 2) ^ p :=
    pow_le_pow_left₀ (sq_nonneg τ) (by nlinarith [sq_nonneg τ]) p
  have h2 : (a ^ 2) ^ (2 * q - p) ≤ (a ^ 2 + τ ^ 2) ^ (2 * q - p) :=
    pow_le_pow_left₀ (sq_nonneg a) (by nlinarith [sq_nonneg τ]) (2 * q - p)
  have e1 : (|τ| ^ p) ^ 2 = (τ ^ 2) ^ p := by
    rw [← pow_mul, mul_comm, pow_mul, sq_abs]
  have e2 : (a ^ (2 * q - p)) ^ 2 = (a ^ 2) ^ (2 * q - p) := by
    rw [← pow_mul, mul_comm, pow_mul]
  have hmul : (τ ^ 2) ^ p * (a ^ 2) ^ (2 * q - p)
      ≤ (a ^ 2 + τ ^ 2) ^ p * (a ^ 2 + τ ^ 2) ^ (2 * q - p) :=
    mul_le_mul h1 h2 (pow_nonneg (sq_nonneg a) _) (le_of_lt (pow_pos hA p))
  have hpqsum : p + (2 * q - p) = 2 * q := by omega
  have hpow : (a ^ 2 + τ ^ 2) ^ p * (a ^ 2 + τ ^ 2) ^ (2 * q - p)
      = ((a ^ 2 + τ ^ 2) ^ q) ^ 2 := by
    rw [← pow_add, hpqsum, mul_comm 2 q, pow_mul]
  have hsq : ((|τ| ^ p) * a ^ (2 * q - p)) ^ 2 ≤ ((a ^ 2 + τ ^ 2) ^ q) ^ 2 := by
    rw [mul_pow, e1, e2, ← hpow]
    exact hmul
  have hX : |τ| ^ p * a ^ (2 * q - p) ≤ (a ^ 2 + τ ^ 2) ^ q := by
    by_contra hc
    have hc' : (a ^ 2 + τ ^ 2) ^ q < |τ| ^ p * a ^ (2 * q - p) := lt_of_not_ge hc
    have hY : (0 : ℝ) < (a ^ 2 + τ ^ 2) ^ q := hden
    have hXpos : (0 : ℝ) < |τ| ^ p * a ^ (2 * q - p) := lt_trans hY hc'
    have hp1 : (0 : ℝ) < |τ| ^ p * a ^ (2 * q - p) - (a ^ 2 + τ ^ 2) ^ q := by linarith
    have hp2 : (0 : ℝ) < |τ| ^ p * a ^ (2 * q - p) + (a ^ 2 + τ ^ 2) ^ q := by linarith
    have hpos := mul_pos hp1 hp2
    nlinarith [hpos, hsq]
  have hstep : |τ| ^ p ≤ (a ^ 2 + τ ^ 2) ^ q / a ^ (2 * q - p) :=
    (le_div_iff₀ hapos).mpr hX
  rw [ratTerm, abs_div, abs_pow, abs_of_pos hden, inv_pow, div_le_iff₀ hden, ← div_eq_inv_mul]
  exact hstep

private theorem Ak_eq_ratTerm (k : ℕ) (τ : ℝ) : Ak k τ = -ratTerm (aK k) 0 2 τ - Mk k := by
  have hz : (aK k ^ 2 + τ ^ 2) ^ (-2 : ℤ) = ratTerm (aK k) 0 2 τ := by
    have h1 : (-2 : ℤ) = -((2 : ℕ) : ℤ) := by norm_num
    rw [h1, zpow_neg, zpow_natCast, ratTerm]
    simp only [pow_zero]
    rw [inv_eq_one_div]
  unfold Ak
  rw [hz]

private theorem contDiff_Ak (k : ℕ) : ContDiff ℝ ⊤ (Ak k) := by
  have hfun : Ak k = fun τ : ℝ => -ratTerm (aK k) 0 2 τ - Mk k := by
    funext τ
    exact Ak_eq_ratTerm k τ
  rw [hfun]
  have h1 : ContDiff ℝ ⊤ (fun τ : ℝ => ratTerm (aK k) 0 2 τ) :=
    contDiff_ratTerm (a := aK k) (ne_of_gt (aK_pos k)) 0 2
  have h2 : ContDiff ℝ ⊤ (fun τ : ℝ => -ratTerm (aK k) 0 2 τ) := h1.neg
  have h3 : ContDiff ℝ ⊤ (fun _ : ℝ => Mk k) := contDiff_const
  exact h2.sub h3

private def ratStep (t : ℝ × ℕ × ℕ) : List (ℝ × ℕ × ℕ) :=
  match t.2.1 with
  | 0 => [(-2 * t.1 * (t.2.2 : ℝ), 1, t.2.2 + 1)]
  | m + 1 => [(t.1 * ((m + 1 : ℕ) : ℝ), m, t.2.2),
      (-2 * t.1 * (t.2.2 : ℝ), m + 2, t.2.2 + 1)]

private theorem ratStep_mem_bounds {t : ℝ × ℕ × ℕ} {b : ℕ}
    (ht1 : t.2.1 ≤ 2 * t.2.2) (ht2 : 2 * t.2.2 - t.2.1 ≤ b) :
    ∀ s ∈ ratStep t, s.2.1 ≤ 2 * s.2.2 ∧ 2 * s.2.2 - s.2.1 ≤ b + 1 := by
  rcases t with ⟨c, p, q⟩
  dsimp only at ht1 ht2
  rcases p with _ | m
  · intro s hs
    simp only [ratStep, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    dsimp only
    omega
  · intro s hs
    simp only [ratStep, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h
    · subst h
      dsimp only
      omega
    · subst h
      dsimp only
      omega

private theorem hasDerivAt_list_sum {a : ℝ} (ha : a ≠ 0) (L : List (ℝ × ℕ × ℕ)) (τ : ℝ) :
    HasDerivAt (fun y : ℝ => (L.map (fun t => t.1 * ratTerm a t.2.1 t.2.2 y)).sum)
      ((L.map (fun t => t.1 * (↑t.2.1 * ratTerm a (t.2.1 - 1) t.2.2 τ
        - 2 * ↑t.2.2 * ratTerm a (t.2.1 + 1) (t.2.2 + 1) τ))).sum) τ := by
  induction L with
  | nil =>
    simpa using hasDerivAt_const τ (0 : ℝ)
  | cons t L ih =>
    have ht : HasDerivAt (fun y : ℝ => t.1 * ratTerm a t.2.1 t.2.2 y)
        (t.1 * (↑t.2.1 * ratTerm a (t.2.1 - 1) t.2.2 τ
          - 2 * ↑t.2.2 * ratTerm a (t.2.1 + 1) (t.2.2 + 1) τ)) τ :=
      (hasDerivAt_ratTerm ha t.2.1 t.2.2 τ).const_mul t.1
    have h := ht.add ih
    have hfun : (fun y : ℝ => (List.map (fun t => t.1 * ratTerm a t.2.1 t.2.2 y) (t :: L)).sum)
        = fun y : ℝ => t.1 * ratTerm a t.2.1 t.2.2 y
            + (List.map (fun t => t.1 * ratTerm a t.2.1 t.2.2 y) L).sum := by
      funext y
      simp
    have hval : (List.map (fun t => t.1 * (↑t.2.1 * ratTerm a (t.2.1 - 1) t.2.2 τ
          - 2 * ↑t.2.2 * ratTerm a (t.2.1 + 1) (t.2.2 + 1) τ)) (t :: L)).sum
        = t.1 * (↑t.2.1 * ratTerm a (t.2.1 - 1) t.2.2 τ
          - 2 * ↑t.2.2 * ratTerm a (t.2.1 + 1) (t.2.2 + 1) τ)
          + (List.map (fun t => t.1 * (↑t.2.1 * ratTerm a (t.2.1 - 1) t.2.2 τ
          - 2 * ↑t.2.2 * ratTerm a (t.2.1 + 1) (t.2.2 + 1) τ)) L).sum := by
      simp
    rw [hfun, hval]
    exact h

private theorem ratStep_eq {a : ℝ} (ha : a ≠ 0) (t : ℝ × ℕ × ℕ) (τ : ℝ) :
    t.1 * (↑t.2.1 * ratTerm a (t.2.1 - 1) t.2.2 τ
        - 2 * ↑t.2.2 * ratTerm a (t.2.1 + 1) (t.2.2 + 1) τ)
      = ((ratStep t).map (fun s => s.1 * ratTerm a s.2.1 s.2.2 τ)).sum := by
  rcases t with ⟨c, p, q⟩
  rcases p with _ | m
  · simp only [ratStep, Nat.cast_zero, zero_mul, zero_sub, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    ring
  · simp only [ratStep, Nat.succ_sub_one, Nat.succ_add, Nat.cast_add, Nat.cast_one,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

/-! ### Milestone M4a-2c: iterated derivative bounds for ratTerm and Ak -/

private theorem list_sum_flatMap_map {α β : Type*} (L : List α) (g : α → List β)
    (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map (fun x => ((g x).map f).sum)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem abs_list_sum_le (L : List (ℝ × ℕ × ℕ)) (g : ℝ × ℕ × ℕ → ℝ) :
    |(L.map g).sum| ≤ (L.map (fun t => |g t|)).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc |g t + (L.map g).sum| ≤ |g t| + |(L.map g).sum| := abs_add_le _ _
      _ ≤ |g t| + (L.map (fun t => |g t|)).sum := by linarith

private theorem list_sum_le_of_mem {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : f x ≤ g x := h x (by simp)
    have hL : (L.map f).sum ≤ (L.map g).sum := ih (fun y hy => h y (by simp [hy]))
    linarith

private theorem list_sum_map_mul {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun x => f x * c)).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_map_congr {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x = g x) : (L.map f).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : f x = g x := h x (by simp)
    have hL : (L.map f).sum = (L.map g).sum := ih (fun y hy => h y (by simp [hy]))
    rw [hx, hL]

private theorem list_sum_abs_nonneg (L : List (ℝ × ℕ × ℕ)) :
    (0 : ℝ) ≤ (L.map (fun t => |t.1|)).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [abs_nonneg t.1]

private theorem iteratedDeriv_ratTerm_eq (n : ℕ) :
    ∃ L : List (ℝ × ℕ × ℕ),
      (∀ t ∈ L, t.2.1 ≤ 2 * t.2.2 ∧ 2 * t.2.2 - t.2.1 ≤ n + 4) ∧
      ∀ (a : ℝ), a ≠ 0 → ∀ τ : ℝ,
        iteratedDeriv n (fun y => ratTerm a 0 2 y) τ
          = (L.map (fun t => t.1 * ratTerm a t.2.1 t.2.2 τ)).sum := by
  induction n with
  | zero =>
    refine ⟨[(1, 0, 2)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      dsimp only
      omega
    · intro a ha τ
      rw [iteratedDeriv_zero]
      simp
  | succ n ih =>
    obtain ⟨L, hLb, hLeq⟩ := ih
    refine ⟨L.flatMap ratStep, ?_, ?_⟩
    · intro s hs
      obtain ⟨t, ht, hst⟩ := List.mem_flatMap.mp hs
      obtain ⟨h1, h2⟩ := hLb t ht
      obtain ⟨h3, h4⟩ := ratStep_mem_bounds h1 h2 s hst
      exact ⟨h3, by omega⟩
    · intro a ha τ
      have hfun : iteratedDeriv n (fun y : ℝ => ratTerm a 0 2 y)
          = fun y : ℝ => (L.map (fun t => t.1 * ratTerm a t.2.1 t.2.2 y)).sum :=
        funext (hLeq a ha)
      rw [iteratedDeriv_succ, hfun, (hasDerivAt_list_sum ha L τ).deriv]
      have h1 := list_sum_map_congr L
        (fun t => t.1 * (↑t.2.1 * ratTerm a (t.2.1 - 1) t.2.2 τ
          - 2 * ↑t.2.2 * ratTerm a (t.2.1 + 1) (t.2.2 + 1) τ))
        (fun t => ((ratStep t).map (fun s => s.1 * ratTerm a s.2.1 s.2.2 τ)).sum)
        (fun t _ => ratStep_eq ha t τ)
      have h2 := list_sum_flatMap_map L ratStep (fun s => s.1 * ratTerm a s.2.1 s.2.2 τ)
      rw [h1]
      exact h2.symm

private theorem iteratedDeriv_Ak_bound (d : ℕ) :
    ∃ C > 0, ∀ k τ, |iteratedDeriv d (Ak k) τ| ≤ C * (Mk k) ^ (d + 4) := by
  induction d with
  | zero =>
    refine ⟨2, by norm_num, fun k τ => ?_⟩
    rw [iteratedDeriv_zero, Nat.zero_add]
    have hR : |ratTerm (aK k) 0 2 τ| ≤ (Mk k) ^ 4 := by
      have h := abs_ratTerm_le_inv_pow (aK_pos k) (p := 0) (q := 2) (by omega) τ
      have hexp : 2 * (2 : ℕ) - 0 = 4 := by norm_num
      rw [hexp] at h
      have hle : (aK k)⁻¹ ≤ Mk k := inv_aK_le_Mk k
      have hnn : (0 : ℝ) ≤ (aK k)⁻¹ := le_of_lt (inv_pos.mpr (aK_pos k))
      exact le_trans h (pow_le_pow_left₀ hnn hle 4)
    have htri : |Ak k τ| ≤ |ratTerm (aK k) 0 2 τ| + Mk k := by
      have h := abs_add_le (-ratTerm (aK k) 0 2 τ) (- Mk k)
      rw [abs_neg, abs_neg, abs_of_pos (Mk_pos k)] at h
      have hA : -ratTerm (aK k) 0 2 τ + - Mk k = Ak k τ := by
        rw [Ak_eq_ratTerm k τ]
        ring
      rwa [hA] at h
    have hpow : Mk k ≤ (Mk k) ^ 4 := by
      have h1 : (1 : ℝ) ≤ Mk k := by linarith [two_le_Mk k]
      have h2 := pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 4)
      simpa using h2
    calc |Ak k τ| ≤ |ratTerm (aK k) 0 2 τ| + Mk k := htri
      _ ≤ (Mk k) ^ 4 + Mk k := by linarith
      _ ≤ (Mk k) ^ 4 + (Mk k) ^ 4 := by linarith
      _ = 2 * (Mk k) ^ 4 := by ring
  | succ n ih =>
    obtain ⟨L, hLb, hLeq⟩ := iteratedDeriv_ratTerm_eq (n + 1)
    have hLnn : (0 : ℝ) ≤ (L.map (fun t => |t.1|)).sum := list_sum_abs_nonneg L
    refine ⟨(L.map (fun t => |t.1|)).sum + 1, by linarith, fun k τ => ?_⟩
    have hderiv : deriv (Ak k)
        = fun y : ℝ => -deriv (fun z : ℝ => ratTerm (aK k) 0 2 z) y := by
      have hfun : Ak k = fun y : ℝ => -ratTerm (aK k) 0 2 y - Mk k :=
        funext (Ak_eq_ratTerm k)
      rw [hfun]
      funext y
      have hf := hasDerivAt_ratTerm (a := aK k) (ne_of_gt (aK_pos k)) 0 2 y
      have h1 : HasDerivAt (fun y : ℝ => -ratTerm (aK k) 0 2 y)
          (-(deriv (fun z : ℝ => ratTerm (aK k) 0 2 z) y)) y := by
        have h := hf.neg
        rw [← hf.deriv] at h
        exact h
      have h2 : HasDerivAt (fun _ : ℝ => Mk k) (0 : ℝ) y := hasDerivAt_const y (Mk k)
      have hc : HasDerivAt (fun y : ℝ => -ratTerm (aK k) 0 2 y - Mk k)
          (-(deriv (fun z : ℝ => ratTerm (aK k) 0 2 z) y) - 0) y := h1.sub h2
      rw [hc.deriv]
      ring
    have hstep : (fun y : ℝ => -deriv (fun z : ℝ => ratTerm (aK k) 0 2 z) y)
        = deriv (fun z : ℝ => -ratTerm (aK k) 0 2 z) := by
      funext y
      have hf := hasDerivAt_ratTerm (a := aK k) (ne_of_gt (aK_pos k)) 0 2 y
      have hd : HasDerivAt (fun z : ℝ => -ratTerm (aK k) 0 2 z)
          (-(deriv (fun z : ℝ => ratTerm (aK k) 0 2 z) y)) y := by
        have h := hf.neg
        rw [← hf.deriv] at h
        exact h
      rw [hd.deriv]
    have hmain : iteratedDeriv (n + 1) (Ak k)
        = fun y : ℝ => -iteratedDeriv (n + 1) (fun z : ℝ => ratTerm (aK k) 0 2 z) y := by
      rw [iteratedDeriv_succ', hderiv, hstep, ← iteratedDeriv_succ']
      funext y
      exact iteratedDeriv_neg (n + 1) (fun z : ℝ => ratTerm (aK k) 0 2 z) y
    have hexp : n + 1 + 4 = n + 5 := by omega
    rw [hexp]
    simp only [hmain, abs_neg]
    rw [hLeq (aK k) (ne_of_gt (aK_pos k)) τ]
    have hterm : ∀ t ∈ L,
        |t.1 * ratTerm (aK k) t.2.1 t.2.2 τ| ≤ |t.1| * (Mk k) ^ (n + 5) := by
      intro t ht
      obtain ⟨hb1, hb2⟩ := hLb t ht
      have hrt : |ratTerm (aK k) t.2.1 t.2.2 τ| ≤ (Mk k) ^ (2 * t.2.2 - t.2.1) := by
        have h := abs_ratTerm_le_inv_pow (aK_pos k) hb1 τ
        have hle : (aK k)⁻¹ ≤ Mk k := inv_aK_le_Mk k
        have hnn : (0 : ℝ) ≤ (aK k)⁻¹ := le_of_lt (inv_pos.mpr (aK_pos k))
        exact le_trans h (pow_le_pow_left₀ hnn hle _)
      have hpow : (Mk k) ^ (2 * t.2.2 - t.2.1) ≤ (Mk k) ^ (n + 5) :=
        pow_le_pow_right₀ (by linarith [two_le_Mk k]) (by omega)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hrt hpow) (abs_nonneg t.1)
      rw [abs_mul]
      exact hmul
    calc |(L.map (fun t => t.1 * ratTerm (aK k) t.2.1 t.2.2 τ)).sum|
        ≤ (L.map (fun t => |t.1 * ratTerm (aK k) t.2.1 t.2.2 τ|)).sum :=
          abs_list_sum_le L _
      _ ≤ (L.map (fun t => |t.1| * (Mk k) ^ (n + 5))).sum :=
          list_sum_le_of_mem L _ _ hterm
      _ = (L.map (fun t => |t.1|)).sum * (Mk k) ^ (n + 5) :=
          list_sum_map_mul L (fun t => |t.1|) _
      _ ≤ ((L.map (fun t => |t.1|)).sum + 1) * (Mk k) ^ (n + 5) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt (Mk_pos k)) _)

/-! ### Milestone M4b-1a: G-monomial representation and flat bounds -/

private def g0 (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = qK k then 0 else Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1)

private def monoEval (k : ℕ) (m : ℝ × ℕ × ℕ × List ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = qK k then 0
  else m.1 * (p.2 - qK k) ^ (-(m.2.1 : ℤ)) * (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ m.2.2.1 *
    (m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod *
    Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1)

private def monoSum (k : ℕ) (L : List (ℝ × ℕ × ℕ × List ℕ)) (p : ℝ × ℝ) : ℝ :=
  (L.map (fun m => monoEval k m p)).sum

private def stepList : List ℕ → List (List ℕ)
  | [] => []
  | d :: rest => ((d + 1) :: rest) :: (stepList rest).map (fun ds => d :: ds)

private def monoStepTau (m : ℝ × ℕ × ℕ × List ℕ) : List (ℝ × ℕ × ℕ × List ℕ) :=
  (m.1, m.2.1, m.2.2.1 + 1, 1 :: m.2.2.2) ::
    (stepList m.2.2.2).map (fun ds' => (m.1, m.2.1, m.2.2.1, ds'))

private def monoStepY (m : ℝ × ℕ × ℕ × List ℕ) : List (ℝ × ℕ × ℕ × List ℕ) :=
  (-2 * m.1, m.2.1 + 3, m.2.2.1 + 1, 0 :: m.2.2.2) ::
    (if m.2.1 = 0 then [] else [(-m.1 * (m.2.1 : ℝ), m.2.1 + 1, m.2.2.1, m.2.2.2)]) ++
    (if m.2.2.1 = 0 then [] else
      [(-2 * m.1 * (m.2.2.1 : ℝ), m.2.1 + 3, m.2.2.1, m.2.2.2)])

private def stepTau (L : List (ℝ × ℕ × ℕ × List ℕ)) : List (ℝ × ℕ × ℕ × List ℕ) :=
  L.flatMap monoStepTau

private def stepY (L : List (ℝ × ℕ × ℕ × List ℕ)) : List (ℝ × ℕ × ℕ × List ℕ) :=
  L.flatMap monoStepY

private theorem pow_mul_exp_neg_le_factorial {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    u ^ n * Real.exp (-u) ≤ (Nat.factorial n : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : u ^ n / (Nat.factorial n : ℝ) ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu (n + 1)
    have hmem : u ^ n / (Nat.factorial n : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), u ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => u ^ i / (Nat.factorial i : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    linarith
  have h2 : u ^ n ≤ Real.exp u * (Nat.factorial n : ℝ) := (div_le_iff₀ hpos).mp h1
  have h3 : u ^ n * Real.exp (-u) ≤ Real.exp u * (Nat.factorial n : ℝ) * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
  have h4 : Real.exp u * (Nat.factorial n : ℝ) * Real.exp (-u) = (Nat.factorial n : ℝ) := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h4] at h3
  exact h3

private theorem poly_exp_flat (a : ℝ) (n : ℕ) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u →
      (1 + u) ^ n * Real.exp (a * u) * Real.exp (-2 * Real.exp u) ≤ C * Real.exp (-u) := by
  refine ⟨Real.exp (-2 + ((n : ℝ) + a - 1) ^ 2 / 4), Real.exp_pos _, fun u hu => ?_⟩
  have hexp1 : (1 + u) ^ n ≤ Real.exp ((n : ℝ) * u) := by
    have h : (1 + u) ^ n ≤ (Real.exp u) ^ n :=
      pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + u)
        (by linarith [Real.add_one_le_exp u] : (1 : ℝ) + u ≤ Real.exp u) n
    rw [← Real.exp_nat_mul] at h
    exact h
  have hquad : (1 : ℝ) + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    have hsum : (∑ i ∈ Finset.range 3, u ^ i / (Nat.factorial i : ℝ)) = 1 + u + u ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] <;> ring_nf
    rw [hsum] at h
    exact h
  have h2exp : 2 + 2 * u + u ^ 2 ≤ 2 * Real.exp u := by linarith
  have hkey : (n : ℝ) * u + a * u + u - 2 * Real.exp u ≤ -2 + ((n : ℝ) + a - 1) ^ 2 / 4 := by
    have hsq : (0 : ℝ) ≤ (u - ((n : ℝ) + a - 1) / 2) ^ 2 := sq_nonneg _
    nlinarith [hsq, h2exp]
  have e1 : Real.exp ((n : ℝ) * u) * Real.exp (a * u) * Real.exp (-2 * Real.exp u)
      = Real.exp ((n : ℝ) * u + a * u + -2 * Real.exp u) := by
    rw [← Real.exp_add, ← Real.exp_add]
  have e2 : Real.exp ((n : ℝ) * u + a * u + -2 * Real.exp u)
      = Real.exp ((n : ℝ) * u + a * u + u - 2 * Real.exp u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (1 + u) ^ n * Real.exp (a * u) * Real.exp (-2 * Real.exp u)
      ≤ Real.exp ((n : ℝ) * u) * Real.exp (a * u) * Real.exp (-2 * Real.exp u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp1 (le_of_lt (Real.exp_pos _)))
          (le_of_lt (Real.exp_pos _))
    _ = Real.exp ((n : ℝ) * u + a * u + -2 * Real.exp u) := e1
    _ = Real.exp ((n : ℝ) * u + a * u + u - 2 * Real.exp u) * Real.exp (-u) := e2
    _ ≤ Real.exp (-2 + ((n : ℝ) + a - 1) ^ 2 / 4) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hkey) (le_of_lt (Real.exp_pos _))

private theorem ds_prod_bound (ds : List ℕ) :
    ∃ C > 0, ∃ E : ℕ, ∀ k τ, |(ds.map (fun d => iteratedDeriv d (Ak k) τ)).prod| ≤ C * (Mk k) ^ E := by
  induction ds with
  | nil =>
    refine ⟨1, one_pos, 0, fun k τ => ?_⟩
    simp
  | cons d rest ih =>
    obtain ⟨C1, hC1, h1⟩ := iteratedDeriv_Ak_bound d
    obtain ⟨C2, hC2, E2, h2⟩ := ih
    refine ⟨C1 * C2, mul_pos hC1 hC2, d + 4 + E2, fun k τ => ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [abs_mul]
    have ha := h1 k τ
    have hb := h2 k τ
    have hMk : (0 : ℝ) ≤ Mk k := le_of_lt (Mk_pos k)
    have hb' : (0 : ℝ) ≤ C1 * (Mk k) ^ (d + 4) := mul_nonneg (le_of_lt hC1) (pow_nonneg hMk _)
    calc |iteratedDeriv d (Ak k) τ| * |(rest.map (fun d => iteratedDeriv d (Ak k) τ)).prod|
        ≤ (C1 * (Mk k) ^ (d + 4)) * (C2 * (Mk k) ^ E2) :=
          mul_le_mul ha hb (abs_nonneg _) hb'
      _ = C1 * C2 * (Mk k) ^ (d + 4 + E2) := by
          rw [pow_add]
          ring

private theorem monoEval_flat_bound (m : ℝ × ℕ × ℕ × List ℕ) :
    ∃ C > 0, ∃ E : ℕ, ∀ k (p : ℝ × ℝ),
      |monoEval k m p| ≤ C * (Mk k) ^ E * Real.exp (-(1 / (p.2 - qK k) ^ 2)) := by
  obtain ⟨Cd, hCd, Ed, hd⟩ := ds_prod_bound m.2.2.2
  obtain ⟨Cp, hCp, hp⟩ := poly_exp_flat (m.2.2.1 : ℝ) m.2.1
  have hA : (0 : ℝ) < |m.1| + 1 := by linarith [abs_nonneg m.1]
  have hCpos : (0 : ℝ) < (|m.1| + 1) * Cd * Cp := mul_pos (mul_pos hA hCd) hCp
  refine ⟨(|m.1| + 1) * Cd * Cp, hCpos, Ed, fun k p => ?_⟩
  by_cases hq : p.2 = qK k
  · rw [monoEval, if_pos hq, abs_zero]
    exact mul_nonneg (mul_nonneg (le_of_lt hCpos) (pow_nonneg (le_of_lt (Mk_pos k)) _))
      (le_of_lt (Real.exp_pos _))
  · set t : ℝ := p.2 - qK k with ht_def
    set u : ℝ := 1 / t ^ 2 with hu_def
    have ht : t ≠ 0 := by
      rw [ht_def]
      exact sub_ne_zero.mpr hq
    have ht2 : (0 : ℝ) < t ^ 2 := sq_pos_of_ne_zero ht
    have hu : (0 : ℝ) < u := by
      rw [hu_def]
      exact div_pos one_pos ht2
    have hMkn : (0 : ℝ) ≤ Mk k := le_of_lt (Mk_pos k)
    have h1un : (0 : ℝ) ≤ 1 + u := by linarith
    have hv : |t⁻¹| ≤ 1 + u := by
      have hu_eq : u = (t⁻¹) ^ 2 := by rw [hu_def, inv_pow, one_div]
      rw [hu_eq]
      rcases le_total (0 : ℝ) (t⁻¹) with hsign | hsign
      · rw [abs_of_nonneg hsign]
        nlinarith [sq_nonneg (t⁻¹ - 1)]
      · rw [abs_of_nonpos hsign]
        nlinarith [sq_nonneg (t⁻¹ + 1)]
    have hzpow : |t ^ (-(m.2.1 : ℤ))| ≤ (1 + u) ^ m.2.1 := by
      have h1 : t ^ (-(m.2.1 : ℤ)) = (t⁻¹) ^ m.2.1 := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [h1, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hv m.2.1
    have hexpAk : Real.exp (Real.exp u * Ak k p.1) ≤ Real.exp (-2 * Real.exp u) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (Ak_le_neg_two k p.1) (le_of_lt (Real.exp_pos u))
      linarith
    have heq : |monoEval k m p| = |m.1| * |t ^ (-(m.2.1 : ℤ))| * (Real.exp u) ^ m.2.2.1 *
        |(m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod| *
        Real.exp (Real.exp u * Ak k p.1) := by
      rw [monoEval, if_neg hq]
      simp only [abs_mul]
      rw [← ht_def, ← hu_def]
      rw [abs_of_nonneg (pow_nonneg (le_of_lt (Real.exp_pos u)) _),
        abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    have hpoly := hp u (le_of_lt hu)
    have hprod := hd k p.1
    have eA : (0 : ℝ) ≤ (Real.exp u) ^ m.2.2.1 := pow_nonneg (le_of_lt (Real.exp_pos u)) _
    have eB : (0 : ℝ) ≤ (1 + u) ^ m.2.1 := pow_nonneg h1un _
    have eD : (0 : ℝ) ≤ Real.exp (Real.exp u * Ak k p.1) := le_of_lt (Real.exp_pos _)
    have eE : (0 : ℝ) ≤ Cd * (Mk k) ^ Ed := mul_nonneg (le_of_lt hCd) (pow_nonneg hMkn _)
    have eF : (0 : ℝ) ≤ |(m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod| := abs_nonneg _
    have eH : (0 : ℝ) ≤ |m.1| + 1 := le_of_lt hA
    have s1 : |m.1| * |t ^ (-(m.2.1 : ℤ))| ≤ (|m.1| + 1) * (1 + u) ^ m.2.1 :=
      mul_le_mul (by linarith : |m.1| ≤ |m.1| + 1) hzpow (abs_nonneg _) eH
    have s2 : |m.1| * |t ^ (-(m.2.1 : ℤ))| * (Real.exp u) ^ m.2.2.1
        ≤ (|m.1| + 1) * (1 + u) ^ m.2.1 * (Real.exp u) ^ m.2.2.1 :=
      mul_le_mul_of_nonneg_right s1 eA
    have s3 : |m.1| * |t ^ (-(m.2.1 : ℤ))| * (Real.exp u) ^ m.2.2.1 *
        |(m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod|
        ≤ (|m.1| + 1) * (1 + u) ^ m.2.1 * (Real.exp u) ^ m.2.2.1 * (Cd * (Mk k) ^ Ed) :=
      mul_le_mul s2 hprod eF (mul_nonneg (mul_nonneg eH eB) eA)
    have s4 : |m.1| * |t ^ (-(m.2.1 : ℤ))| * (Real.exp u) ^ m.2.2.1 *
        |(m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod| *
        Real.exp (Real.exp u * Ak k p.1)
        ≤ (|m.1| + 1) * (1 + u) ^ m.2.1 * (Real.exp u) ^ m.2.2.1 * (Cd * (Mk k) ^ Ed) *
          Real.exp (-2 * Real.exp u) :=
      mul_le_mul s3 hexpAk eD (mul_nonneg (mul_nonneg (mul_nonneg eH eB) eA) eE)
    calc |monoEval k m p|
        = |m.1| * |t ^ (-(m.2.1 : ℤ))| * (Real.exp u) ^ m.2.2.1 *
            |(m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod| *
            Real.exp (Real.exp u * Ak k p.1) := heq
      _ ≤ (|m.1| + 1) * (1 + u) ^ m.2.1 * (Real.exp u) ^ m.2.2.1 * (Cd * (Mk k) ^ Ed) *
            Real.exp (-2 * Real.exp u) := s4
      _ = ((|m.1| + 1) * Cd) * ((1 + u) ^ m.2.1 * Real.exp ((m.2.2.1 : ℝ) * u) *
            Real.exp (-2 * Real.exp u) * (Mk k) ^ Ed) := by
            rw [← Real.exp_nat_mul]
            ring
      _ ≤ ((|m.1| + 1) * Cd) * ((Cp * Real.exp (-u)) * (Mk k) ^ Ed) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg eH (le_of_lt hCd))
            exact mul_le_mul_of_nonneg_right hpoly (pow_nonneg hMkn _)
      _ = (|m.1| + 1) * Cd * Cp * (Mk k) ^ Ed * Real.exp (-u) := by ring

private theorem monoSum_bound (L : List (ℝ × ℕ × ℕ × List ℕ)) :
    ∃ C > 0, ∃ E : ℕ, ∀ k (p : ℝ × ℝ), |monoSum k L p| ≤ C * (Mk k) ^ E := by
  induction L with
  | nil =>
    refine ⟨1, one_pos, 0, fun k p => ?_⟩
    simp [monoSum]
  | cons m rest ih =>
    obtain ⟨C1, hC1, E1, h1⟩ := monoEval_flat_bound m
    obtain ⟨C2, hC2, E2, h2⟩ := ih
    refine ⟨C1 + C2, by linarith, max E1 E2, fun k p => ?_⟩
    have hsum : monoSum k (m :: rest) p = monoEval k m p + monoSum k rest p := by
      simp [monoSum]
    rw [hsum]
    have hMkn : (0 : ℝ) ≤ Mk k := le_of_lt (Mk_pos k)
    have hMk1 : (1 : ℝ) ≤ Mk k := by linarith [two_le_Mk k]
    have hpow1 : (Mk k) ^ E1 ≤ (Mk k) ^ max E1 E2 := pow_le_pow_right₀ hMk1 (le_max_left _ _)
    have hpow2 : (Mk k) ^ E2 ≤ (Mk k) ^ max E1 E2 := pow_le_pow_right₀ hMk1 (le_max_right _ _)
    have hexp1 : Real.exp (-(1 / (p.2 - qK k) ^ 2)) ≤ 1 := by
      have hnn : (0 : ℝ) ≤ 1 / (p.2 - qK k) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
      exact Real.exp_le_one_iff.mpr (by linarith)
    have ha := h1 k p
    have hb := h2 k p
    have ha' : |monoEval k m p| ≤ C1 * (Mk k) ^ max E1 E2 := by
      have hnn : (0 : ℝ) ≤ C1 * (Mk k) ^ E1 := mul_nonneg (le_of_lt hC1) (pow_nonneg hMkn _)
      calc |monoEval k m p|
          ≤ C1 * (Mk k) ^ E1 * Real.exp (-(1 / (p.2 - qK k) ^ 2)) := ha
        _ ≤ C1 * (Mk k) ^ E1 * 1 := mul_le_mul_of_nonneg_left hexp1 hnn
        _ = C1 * (Mk k) ^ E1 := mul_one _
        _ ≤ C1 * (Mk k) ^ max E1 E2 := mul_le_mul_of_nonneg_left hpow1 (le_of_lt hC1)
    have hb' : |monoSum k rest p| ≤ C2 * (Mk k) ^ max E1 E2 := by
      calc |monoSum k rest p| ≤ C2 * (Mk k) ^ E2 := hb
        _ ≤ C2 * (Mk k) ^ max E1 E2 := mul_le_mul_of_nonneg_left hpow2 (le_of_lt hC2)
    calc |monoEval k m p + monoSum k rest p|
        ≤ |monoEval k m p| + |monoSum k rest p| := abs_add_le _ _
      _ ≤ C1 * (Mk k) ^ max E1 E2 + C2 * (Mk k) ^ max E1 E2 := add_le_add ha' hb'
      _ = (C1 + C2) * (Mk k) ^ max E1 E2 := by ring

/-! ### Milestone M4b-1b: differentiability of the G-monomial sums -/

private theorem monoSum_eq_zero_of_eq (k : ℕ) (L : List (ℝ × ℕ × ℕ × List ℕ)) {p : ℝ × ℝ}
    (hp : p.2 = qK k) : monoSum k L p = 0 := by
  induction L with
  | nil => simp [monoSum]
  | cons m rest ih =>
    have h1 : monoEval k m p = 0 := by
      rw [monoEval, if_pos hp]
    show monoEval k m p + monoSum k rest p = 0
    rw [h1, ih, zero_add]

private theorem list_sum_map_mul_left {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem hasDerivAt_iteratedDeriv_Ak (k d : ℕ) (τ : ℝ) :
    HasDerivAt (iteratedDeriv d (Ak k)) (iteratedDeriv (d + 1) (Ak k) τ) τ := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv d (Ak k)) τ :=
    ((contDiff_Ak k).differentiable_iteratedDeriv d (by simp)) τ
  have h := hasDerivAt_deriv_iff.mpr hdiff
  rw [iteratedDeriv_succ]
  exact h

private theorem hasDerivAt_ds_prod (k : ℕ) (ds : List ℕ) (τ : ℝ) :
    HasDerivAt (fun y : ℝ => (ds.map (fun d => iteratedDeriv d (Ak k) y)).prod)
      ((stepList ds).map (fun ds' => (ds'.map (fun d => iteratedDeriv d (Ak k) τ)).prod)).sum τ := by
  induction ds with
  | nil =>
    simpa [stepList] using hasDerivAt_const τ (1 : ℝ)
  | cons d rest ih =>
    have hd : HasDerivAt (fun y : ℝ => iteratedDeriv d (Ak k) y)
        (iteratedDeriv (d + 1) (Ak k) τ) τ := hasDerivAt_iteratedDeriv_Ak k d τ
    have htail : (((stepList rest).map (fun ds => d :: ds)).map
        (fun ds' => (ds'.map (fun d => iteratedDeriv d (Ak k) τ)).prod)).sum
        = iteratedDeriv d (Ak k) τ *
          ((stepList rest).map
            (fun ds' => (ds'.map (fun d => iteratedDeriv d (Ak k) τ)).prod)).sum := by
      rw [List.map_map]
      have hfun : ((fun ds' => (ds'.map (fun d => iteratedDeriv d (Ak k) τ)).prod) ∘
            fun ds => d :: ds)
          = (fun ds => iteratedDeriv d (Ak k) τ *
              (ds.map (fun d => iteratedDeriv d (Ak k) τ)).prod) := by
        funext ds
        simp [List.map_cons, List.prod_cons]
      rw [hfun, list_sum_map_mul_left]
    have hfun' : (fun y : ℝ => ((d :: rest).map (fun d => iteratedDeriv d (Ak k) y)).prod)
        = (fun y : ℝ => iteratedDeriv d (Ak k) y *
            (rest.map (fun d => iteratedDeriv d (Ak k) y)).prod) := by
      funext y
      simp [List.map_cons, List.prod_cons]
    rw [hfun']
    have hmul := hd.mul ih
    have hderiv : iteratedDeriv (d + 1) (Ak k) τ *
        (rest.map (fun d => iteratedDeriv d (Ak k) τ)).prod +
        iteratedDeriv d (Ak k) τ *
          ((stepList rest).map
            (fun ds' => (ds'.map (fun d => iteratedDeriv d (Ak k) τ)).prod)).sum
        = ((stepList (d :: rest)).map
            (fun ds' => (ds'.map (fun d => iteratedDeriv d (Ak k) τ)).prod)).sum := by
      rw [show stepList (d :: rest) = ((d + 1) :: rest) :: (stepList rest).map (fun ds => d :: ds)
        from rfl]
      rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, htail]
    rw [hderiv] at hmul
    exact hmul

private theorem hasDerivAt_sub_zpow_neg {q y : ℝ} (hy : y ≠ q) (a : ℕ) :
    HasDerivAt (fun x : ℝ => (x - q) ^ (-(a : ℤ)))
      (if a = 0 then 0 else -(a : ℝ) * (y - q) ^ (-((a + 1 : ℕ) : ℤ))) y := by
  cases a with
  | zero =>
    have hfun : (fun x : ℝ => (x - q) ^ (-((0 : ℕ) : ℤ))) = fun _ : ℝ => (1 : ℝ) := by
      funext x
      simp
    rw [hfun, if_pos rfl]
    simpa using hasDerivAt_const y (1 : ℝ)
  | succ a =>
    rw [if_neg (Nat.succ_ne_zero a)]
    have hne : y - q ≠ 0 := sub_ne_zero.mpr hy
    have hbase : HasDerivAt (fun x : ℝ => x - q) (1 : ℝ) y := by
      simpa using (hasDerivAt_id y).sub_const q
    have hcomp := (hasDerivAt_zpow (-((a + 1 : ℕ) : ℤ)) (y - q) (Or.inl hne)).comp y hbase
    have h' : HasDerivAt (fun x : ℝ => (x - q) ^ (-((a + 1 : ℕ) : ℤ)))
        ((-((a + 1 : ℕ) : ℤ) : ℝ) * (y - q) ^ (-((a + 1 : ℕ) : ℤ) - 1)) y := by
      simpa [Function.comp_def] using hcomp
    have hcoef : ((-((a + 1 : ℕ) : ℤ) : ℝ)) = -(↑(a + 1) : ℝ) := by push_cast; ring
    have hexp : (-((a + 1 : ℕ) : ℤ) - 1) = -((a + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [hcoef, hexp] at h'

private theorem hasDerivAt_exp_inv_sq_pow {q y : ℝ} (hy : y ≠ q) (b : ℕ) :
    HasDerivAt (fun x : ℝ => (Real.exp (1 / (x - q) ^ 2)) ^ b)
      (if b = 0 then 0
        else (-2 * (b : ℝ)) * (y - q) ^ (-(3 : ℤ)) * (Real.exp (1 / (y - q) ^ 2)) ^ b) y := by
  cases b with
  | zero =>
    have hfun : (fun x : ℝ => (Real.exp (1 / (x - q) ^ 2)) ^ (0 : ℕ)) = fun _ : ℝ => (1 : ℝ) := by
      funext x
      simp
    rw [hfun, if_pos rfl]
    simpa using hasDerivAt_const y (1 : ℝ)
  | succ b =>
    rw [if_neg (Nat.succ_ne_zero b)]
    have hne : y - q ≠ 0 := sub_ne_zero.mpr hy
    have hu : HasDerivAt (fun x : ℝ => 1 / (x - q) ^ 2)
        ((-2 : ℝ) * (y - q) ^ (-(3 : ℤ))) y := by
      have hb : HasDerivAt (fun x : ℝ => x - q) (1 : ℝ) y := by
        simpa using (hasDerivAt_id y).sub_const q
      have h := (hasDerivAt_zpow (-(2 : ℤ)) (y - q) (Or.inl hne)).comp y hb
      have h' : HasDerivAt (fun x : ℝ => (x - q) ^ (-(2 : ℤ)))
          ((-(2 : ℤ) : ℝ) * (y - q) ^ (-(2 : ℤ) - 1)) y := by
        simpa [Function.comp_def] using h
      have hfun_u : (fun x : ℝ => 1 / (x - q) ^ 2) = (fun x : ℝ => (x - q) ^ (-(2 : ℤ))) := by
        funext x
        have h2 : (-(2 : ℤ)) = -((2 : ℕ) : ℤ) := by norm_num
        rw [h2, zpow_neg, zpow_natCast, one_div]
      rw [hfun_u]
      have hcoef : ((-(2 : ℤ) : ℝ)) = (-2 : ℝ) := by norm_num
      have hexp : (-(2 : ℤ) - 1) = -(3 : ℤ) := by norm_num
      rwa [hcoef, hexp] at h'
    have hexp1 : HasDerivAt (fun x : ℝ => Real.exp (1 / (x - q) ^ 2))
        (Real.exp (1 / (y - q) ^ 2) * ((-2 : ℝ) * (y - q) ^ (-(3 : ℤ)))) y :=
      hu.exp
    have hpow2 := hexp1.pow (b + 1)
    have hval : (((b + 1 : ℕ) : ℝ) * (Real.exp (1 / (y - q) ^ 2)) ^ (b + 1 - 1) *
        (Real.exp (1 / (y - q) ^ 2) * ((-2 : ℝ) * (y - q) ^ (-(3 : ℤ)))))
        = (-2 * ((b + 1 : ℕ) : ℝ)) * (y - q) ^ (-(3 : ℤ)) *
            (Real.exp (1 / (y - q) ^ 2)) ^ (b + 1) := by
      rw [Nat.add_sub_cancel, pow_succ]
      ring
    rw [hval] at hpow2
    exact hpow2

private theorem hasDerivAt_exp_factor_tau (k : ℕ) (τ y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (Real.exp (1 / (y - qK k) ^ 2) * Ak k t))
      (Real.exp (1 / (y - qK k) ^ 2) * iteratedDeriv 1 (Ak k) τ *
        Real.exp (Real.exp (1 / (y - qK k) ^ 2) * Ak k τ)) τ := by
  have ha : HasDerivAt (Ak k) (iteratedDeriv 1 (Ak k) τ) τ := by
    simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv_Ak k 0 τ
  have hc : HasDerivAt (fun t : ℝ => Real.exp (1 / (y - qK k) ^ 2) * Ak k t)
      (Real.exp (1 / (y - qK k) ^ 2) * iteratedDeriv 1 (Ak k) τ) τ :=
    ha.const_mul (Real.exp (1 / (y - qK k) ^ 2))
  have hcomp := hc.exp
  have hval : Real.exp (Real.exp (1 / (y - qK k) ^ 2) * Ak k τ) *
      (Real.exp (1 / (y - qK k) ^ 2) * iteratedDeriv 1 (Ak k) τ)
      = Real.exp (1 / (y - qK k) ^ 2) * iteratedDeriv 1 (Ak k) τ *
        Real.exp (Real.exp (1 / (y - qK k) ^ 2) * Ak k τ) := mul_comm _ _
  rw [hval] at hcomp
  exact hcomp

private theorem hasDerivAt_exp_factor_y (k : ℕ) (τ : ℝ) {y : ℝ} (hy : y ≠ qK k) :
    HasDerivAt (fun s : ℝ => Real.exp (Real.exp (1 / (s - qK k) ^ 2) * Ak k τ))
      (-2 * (y - qK k) ^ (-(3 : ℤ)) * Real.exp (1 / (y - qK k) ^ 2) *
        iteratedDeriv 0 (Ak k) τ *
        Real.exp (Real.exp (1 / (y - qK k) ^ 2) * Ak k τ)) y := by
  have hu := hasDerivAt_exp_inv_sq_pow (q := qK k) hy 1
  rw [if_neg Nat.one_ne_zero] at hu
  have hfun : (fun s : ℝ => (Real.exp (1 / (s - qK k) ^ 2)) ^ (1 : ℕ) * Ak k τ)
      = (fun s : ℝ => Real.exp (1 / (s - qK k) ^ 2) * Ak k τ) := by
    funext s
    simp
  have hmul : HasDerivAt (fun s : ℝ => Real.exp (1 / (s - qK k) ^ 2) * Ak k τ)
      (((-2 * ((1 : ℕ) : ℝ)) * (y - qK k) ^ (-(3 : ℤ)) *
        (Real.exp (1 / (y - qK k) ^ 2)) ^ (1 : ℕ)) * Ak k τ) y := by
    rw [← hfun]
    exact hu.mul_const (Ak k τ)
  have hcomp := hmul.exp
  have hval : Real.exp (Real.exp (1 / (y - qK k) ^ 2) * Ak k τ) *
      (((-2 * ((1 : ℕ) : ℝ)) * (y - qK k) ^ (-(3 : ℤ)) *
        (Real.exp (1 / (y - qK k) ^ 2)) ^ (1 : ℕ)) * Ak k τ)
      = -2 * (y - qK k) ^ (-(3 : ℤ)) * Real.exp (1 / (y - qK k) ^ 2) *
        iteratedDeriv 0 (Ak k) τ *
        Real.exp (Real.exp (1 / (y - qK k) ^ 2) * Ak k τ) := by
    rw [iteratedDeriv_zero]
    norm_num
    ring
  rw [hval] at hcomp
  exact hcomp

private theorem monoSum_append (k : ℕ) (L₁ L₂ : List (ℝ × ℕ × ℕ × List ℕ)) (p : ℝ × ℝ) :
    monoSum k (L₁ ++ L₂) p = monoSum k L₁ p + monoSum k L₂ p := by
  simp [monoSum, List.map_append, List.sum_append]

private theorem monoSum_flatMap (k : ℕ) (L : List (ℝ × ℕ × ℕ × List ℕ))
    (f : ℝ × ℕ × ℕ × List ℕ → List (ℝ × ℕ × ℕ × List ℕ)) (p : ℝ × ℝ) :
    monoSum k (L.flatMap f) p = (L.map (fun m => monoSum k (f m) p)).sum := by
  induction L with
  | nil => simp [monoSum]
  | cons m rest ih =>
    rw [List.flatMap_cons, monoSum_append, ih, List.map_cons, List.sum_cons]

private theorem monoSum_map (k : ℕ) {α : Type*} (L : List α)
    (f : α → ℝ × ℕ × ℕ × List ℕ) (p : ℝ × ℝ) :
    monoSum k (L.map f) p = (L.map (fun x => monoEval k (f x) p)).sum := by
  simp [monoSum, List.map_map, Function.comp_def]

private theorem monoSum_map_same_shape (k : ℕ) (c : ℝ) (a b : ℕ) (L : List (List ℕ))
    {p : ℝ × ℝ} (hp : p.2 ≠ qK k) :
    monoSum k (L.map (fun ds' => (c, a, b, ds'))) p =
      c * (p.2 - qK k) ^ (-(a : ℤ)) * (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ b *
          Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1) *
        (L.map (fun ds' => (ds'.map (fun d => iteratedDeriv d (Ak k) p.1)).prod)).sum := by
  rw [monoSum_map]
  rw [← list_sum_map_mul_left (L := L)
    (f := fun ds' => (ds'.map (fun d => iteratedDeriv d (Ak k) p.1)).prod)
    (c := c * (p.2 - qK k) ^ (-(a : ℤ)) * (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ b *
      Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1))]
  have hfun : (fun ds' : List ℕ => monoEval k (c, a, b, ds') p) =
      (fun ds' : List ℕ => c * (p.2 - qK k) ^ (-(a : ℤ)) *
        (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ b *
        Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1) *
        (ds'.map (fun d => iteratedDeriv d (Ak k) p.1)).prod) := by
    funext ds'
    simp only [monoEval, if_neg hp]
    ring
  rw [hfun]

private theorem monoSum_monoStepTau_eq (k : ℕ) (m : ℝ × ℕ × ℕ × List ℕ) {p : ℝ × ℝ}
    (hp : p.2 ≠ qK k) :
    monoSum k (monoStepTau m) p =
      m.1 * (p.2 - qK k) ^ (-(m.2.1 : ℤ)) * (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ (m.2.2.1 + 1) *
          (iteratedDeriv 1 (Ak k) p.1 * (m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod) *
          Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1) +
        m.1 * (p.2 - qK k) ^ (-(m.2.1 : ℤ)) * (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ m.2.2.1 *
          Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1) *
          ((stepList m.2.2.2).map
            (fun ds' => (ds'.map (fun d => iteratedDeriv d (Ak k) p.1)).prod)).sum := by
  have h1 : monoEval k (m.1, m.2.1, m.2.2.1 + 1, 1 :: m.2.2.2) p =
      m.1 * (p.2 - qK k) ^ (-(m.2.1 : ℤ)) * (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ (m.2.2.1 + 1) *
          (iteratedDeriv 1 (Ak k) p.1 * (m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod) *
          Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1) := by
    simp only [monoEval, if_neg hp, List.map_cons, List.prod_cons]
  have h2 := monoSum_map_same_shape k m.1 m.2.1 m.2.2.1 (stepList m.2.2.2) (p := p) hp
  have hstep : monoSum k (monoStepTau m) p =
      monoEval k (m.1, m.2.1, m.2.2.1 + 1, 1 :: m.2.2.2) p +
        monoSum k ((stepList m.2.2.2).map (fun ds' => (m.1, m.2.1, m.2.2.1, ds'))) p := by
    simp [monoSum, monoStepTau]
  rw [hstep, h1, h2]

private theorem monoSum_monoStepY_eq (k : ℕ) (m : ℝ × ℕ × ℕ × List ℕ) {p : ℝ × ℝ}
    (hp : p.2 ≠ qK k) :
    monoSum k (monoStepY m) p =
      (-2 * m.1) * (p.2 - qK k) ^ (-((m.2.1 + 3 : ℕ) : ℤ)) *
          (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ (m.2.2.1 + 1) *
          (iteratedDeriv 0 (Ak k) p.1 * (m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod) *
          Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1) +
        (if m.2.1 = 0 then 0 else
          (-m.1 * (m.2.1 : ℝ)) * (p.2 - qK k) ^ (-((m.2.1 + 1 : ℕ) : ℤ)) *
            (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ m.2.2.1 *
            (m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod *
            Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1)) +
        (if m.2.2.1 = 0 then 0 else
          (-2 * m.1 * (m.2.2.1 : ℝ)) * (p.2 - qK k) ^ (-((m.2.1 + 3 : ℕ) : ℤ)) *
            (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ m.2.2.1 *
            (m.2.2.2.map (fun d => iteratedDeriv d (Ak k) p.1)).prod *
            Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1)) := by
  have hE : ∀ (c' : ℝ) (a' b' : ℕ) (ds' : List ℕ),
      monoEval k (c', a', b', ds') p = c' * (p.2 - qK k) ^ (-(a' : ℤ)) *
        (Real.exp (1 / (p.2 - qK k) ^ 2)) ^ b' *
        (ds'.map (fun d => iteratedDeriv d (Ak k) p.1)).prod *
        Real.exp (Real.exp (1 / (p.2 - qK k) ^ 2) * Ak k p.1) := fun c' a' b' ds' => by
    simp only [monoEval, if_neg hp]
  have hunf : monoStepY m = (-2 * m.1, m.2.1 + 3, m.2.2.1 + 1, 0 :: m.2.2.2) ::
      ((if m.2.1 = 0 then [] else [(-m.1 * (m.2.1 : ℝ), m.2.1 + 1, m.2.2.1, m.2.2.2)]) ++
       (if m.2.2.1 = 0 then [] else
         [(-2 * m.1 * (m.2.2.1 : ℝ), m.2.1 + 3, m.2.2.1, m.2.2.2)])) := rfl
  rw [hunf]
  split_ifs with ha hb <;>
    simp only [List.nil_append, List.append_nil, monoSum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.map_append, List.sum_append, List.prod_cons, hE] <;>
    ring

private theorem hasFDerivAt_monoEval (k : ℕ) (m : ℝ × ℕ × ℕ × List ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (monoEval k m)
      ((monoSum k (monoStepTau m) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (monoSum k (monoStepY m) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  by_cases hp : p.2 = qK k
  · rcases p with ⟨τ, y⟩
    dsimp only at hp ⊢
    subst hp
    obtain ⟨C, hC, E, hflat⟩ := monoEval_flat_bound m
    have hc : (0 : ℝ) ≤ C * (Mk k) ^ E :=
      mul_nonneg (le_of_lt hC) (pow_nonneg (le_of_lt (Mk_pos k)) E)
    have h0 := hasFDerivAt_zero_of_flat (monoEval k m) hc (qK k)
      (fun x => by simp [monoEval]) (fun x y => hflat k (x, y)) τ
    have hder : ((monoSum k (monoStepTau m) (τ, qK k)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (monoSum k (monoStepY m) (τ, qK k)) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) := by
      rw [monoSum_eq_zero_of_eq k (monoStepTau m) (p := (τ, qK k)) rfl,
        monoSum_eq_zero_of_eq k (monoStepY m) (p := (τ, qK k)) rfl]
      simp
    rw [hder]
    exact h0
  · have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd
    have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst
    have hA := ((hasDerivAt_sub_zpow_neg hp m.2.1).comp_hasFDerivAt p hsnd).const_mul m.1
    have hB := (hasDerivAt_exp_inv_sq_pow hp m.2.2.1).comp_hasFDerivAt p hsnd
    have hC := (hasDerivAt_ds_prod k m.2.2.2 p.1).comp_hasFDerivAt p hfst
    have hD := (((hasDerivAt_exp_inv_sq_pow hp 1).comp_hasFDerivAt p hsnd).mul
      ((hasDerivAt_iteratedDeriv_Ak k 0 p.1).comp_hasFDerivAt p hfst)).exp
    have hF := ((hA.mul hB).mul hC).mul hD
    have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 p, x.2 ≠ qK k :=
      continuous_snd.continuousAt.eventually_ne hp
    have hf : HasFDerivAt (monoEval k m) _ p :=
      hF.congr_of_eventuallyEq (hev.mono fun x hx => by
        simp only [monoEval, if_neg hx, Function.comp_apply, Pi.mul_apply, pow_one,
          iteratedDeriv_zero])
    suffices hclm :
        ((monoSum k (monoStepTau m) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (monoSum k (monoStepY m) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) = _ by
      rw [hclm]
      exact hf
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨u, w⟩ := x
    have hsub : p.2 - qK k ≠ 0 := sub_ne_zero.mpr hp
    have hz : (p.2 - qK k) ^ (-((m.2.1 + 3 : ℕ) : ℤ)) =
        (p.2 - qK k) ^ (-(m.2.1 : ℤ)) * (p.2 - qK k) ^ (-(3 : ℤ)) := by
      rw [← zpow_add₀ hsub]
      congr 1
      push_cast
      ring
    have hfstv : (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, w) = u := by simp
    have hsndv : (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, w) = w := by simp
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hfstv, hsndv, Function.comp_apply, Pi.mul_apply, monoSum_monoStepTau_eq k m hp,
      monoSum_monoStepY_eq k m hp, pow_succ, pow_one, iteratedDeriv_zero,
      Nat.zero_add, Nat.cast_one, one_ne_zero, ↓reduceIte, hz]
    split_ifs <;> ring

private theorem hasFDerivAt_monoSum (k : ℕ) (L : List (ℝ × ℕ × ℕ × List ℕ)) (p : ℝ × ℝ) :
    HasFDerivAt (monoSum k L)
      ((monoSum k (stepTau L) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (monoSum k (stepY L) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  induction L with
  | nil =>
    have h0 : HasFDerivAt (fun _ : ℝ × ℝ => (0 : ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p :=
      hasFDerivAt_const (0 : ℝ) p
    have hfun : monoSum k ([] : List (ℝ × ℕ × ℕ × List ℕ)) = fun _ : ℝ × ℝ => (0 : ℝ) := by
      funext x
      simp [monoSum]
    have hder : (0 : (ℝ × ℝ) →L[ℝ] ℝ) =
        ((monoSum k (stepTau []) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (monoSum k (stepY []) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      simp [stepTau, stepY, monoSum]
    rw [hfun, ← hder]
    exact h0
  | cons m rest ih =>
    have hm := hasFDerivAt_monoEval k m p
    have hadd := hm.add ih
    have hfun : monoSum k (m :: rest) = fun x => monoEval k m x + monoSum k rest x := by
      funext x
      simp [monoSum, List.map_cons, List.sum_cons]
    have hder :
        (((monoSum k (monoStepTau m) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (monoSum k (monoStepY m) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          ((monoSum k (stepTau rest) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (monoSum k (stepY rest) p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        ((monoSum k (stepTau (m :: rest)) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (monoSum k (stepY (m :: rest)) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      simp only [stepTau, stepY, List.flatMap_cons, monoSum_append, add_smul]
      abel
    rw [hfun, ← hder]
    exact hadd

private theorem fderiv_monoSum (k : ℕ) (L : List (ℝ × ℕ × ℕ × List ℕ)) (p : ℝ × ℝ) :
    fderiv ℝ (monoSum k L) p =
      (monoSum k (stepTau L) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (monoSum k (stepY L) p) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_monoSum k L p).fderiv

private theorem monoSum_contDiff_and_bound (n : ℕ) :
    ∀ L : List (ℝ × ℕ × ℕ × List ℕ),
      (∀ k, ContDiff ℝ (n : ℕ∞) (monoSum k L)) ∧
        ∃ C > 0, ∃ E : ℕ, ∀ k (p : ℝ × ℝ), ‖iteratedFDeriv ℝ n (monoSum k L) p‖ ≤ C * (Mk k) ^ E := by
  induction n with
  | zero =>
    intro L
    refine ⟨fun k => ?_, ?_⟩
    · have hcont : Continuous (monoSum k L) :=
        continuous_iff_continuousAt.mpr fun p => (hasFDerivAt_monoSum k L p).continuousAt
      simpa using (contDiff_zero.mpr hcont : ContDiff ℝ 0 (monoSum k L))
    · obtain ⟨C, hC, E, hB⟩ := monoSum_bound L
      refine ⟨C, hC, E, fun k p => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hB k p
  | succ n ih =>
    intro L
    obtain ⟨hCD1, C₁, hC₁, E₁, hB₁⟩ := ih (stepTau L)
    obtain ⟨hCD2, C₂, hC₂, E₂, hB₂⟩ := ih (stepY L)
    let L_fst : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let L_snd : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hfderiv : ∀ k,
        fderiv ℝ (monoSum k L) =
          (L_fst ∘ monoSum k (stepTau L)) + (L_snd ∘ monoSum k (stepY L)) := by
      intro k
      funext p
      rw [fderiv_monoSum]
      apply ContinuousLinearMap.ext
      intro ⟨u, w⟩
      simp [L_fst, L_snd, mul_comm]
    refine ⟨fun k => ?_, ?_⟩
    · have hcast : (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 := by
        push_cast; rfl
      rw [hcast, contDiff_succ_iff_fderiv]
      refine ⟨fun p => (hasFDerivAt_monoSum k L p).differentiableAt,
        fun h => absurd h (WithTop.coe_ne_top), ?_⟩
      rw [hfderiv k]
      exact (L_fst.contDiff.comp (hCD1 k)).add (L_snd.contDiff.comp (hCD2 k))
    · refine ⟨(‖L_fst‖ + 1) * C₁ + (‖L_snd‖ + 1) * C₂, by positivity, max E₁ E₂, fun k p => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, hfderiv k]
      have h1 : ContDiff ℝ n (L_fst ∘ monoSum k (stepTau L)) := by
        simpa using L_fst.contDiff.comp (hCD1 k)
      have h2 : ContDiff ℝ n (L_snd ∘ monoSum k (stepY L)) := by
        simpa using L_snd.contDiff.comp (hCD2 k)
      rw [iteratedFDeriv_add h1 h2]
      have hL1 := L_fst.norm_iteratedFDeriv_comp_left ((hCD1 k).contDiffAt) (n := n) (by simp) (x := p)
      have hL2 := L_snd.norm_iteratedFDeriv_comp_left ((hCD2 k).contDiffAt) (n := n) (by simp) (x := p)
      have hMk1 : (1 : ℝ) ≤ Mk k := by linarith [two_le_Mk k]
      have hE1 : (Mk k) ^ E₁ ≤ (Mk k) ^ max E₁ E₂ :=
        pow_le_pow_right₀ hMk1 (le_max_left E₁ E₂)
      have hE2 : (Mk k) ^ E₂ ≤ (Mk k) ^ max E₁ E₂ :=
        pow_le_pow_right₀ hMk1 (le_max_right E₁ E₂)
      have hb1 : ‖iteratedFDeriv ℝ n (L_fst ∘ monoSum k (stepTau L)) p‖ ≤
          (‖L_fst‖ + 1) * C₁ * (Mk k) ^ max E₁ E₂ := by
        calc ‖iteratedFDeriv ℝ n (L_fst ∘ monoSum k (stepTau L)) p‖
            ≤ ‖L_fst‖ * ‖iteratedFDeriv ℝ n (monoSum k (stepTau L)) p‖ := hL1
          _ ≤ ‖L_fst‖ * (C₁ * (Mk k) ^ E₁) :=
              mul_le_mul_of_nonneg_left (hB₁ k p) (norm_nonneg L_fst)
          _ ≤ (‖L_fst‖ + 1) * (C₁ * (Mk k) ^ max E₁ E₂) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hE1 (le_of_lt hC₁))
                (mul_nonneg (le_of_lt hC₁) (pow_nonneg (le_of_lt (Mk_pos k)) _))
                (by positivity)
          _ = (‖L_fst‖ + 1) * C₁ * (Mk k) ^ max E₁ E₂ := by ring
      have hb2 : ‖iteratedFDeriv ℝ n (L_snd ∘ monoSum k (stepY L)) p‖ ≤
          (‖L_snd‖ + 1) * C₂ * (Mk k) ^ max E₁ E₂ := by
        calc ‖iteratedFDeriv ℝ n (L_snd ∘ monoSum k (stepY L)) p‖
            ≤ ‖L_snd‖ * ‖iteratedFDeriv ℝ n (monoSum k (stepY L)) p‖ := hL2
          _ ≤ ‖L_snd‖ * (C₂ * (Mk k) ^ E₂) :=
              mul_le_mul_of_nonneg_left (hB₂ k p) (norm_nonneg L_snd)
          _ ≤ (‖L_snd‖ + 1) * (C₂ * (Mk k) ^ max E₁ E₂) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hE2 (le_of_lt hC₂))
                (mul_nonneg (le_of_lt hC₂) (pow_nonneg (le_of_lt (Mk_pos k)) _))
                (by positivity)
          _ = (‖L_snd‖ + 1) * C₂ * (Mk k) ^ max E₁ E₂ := by ring
      calc ‖(iteratedFDeriv ℝ n (L_fst ∘ monoSum k (stepTau L)) +
              iteratedFDeriv ℝ n (L_snd ∘ monoSum k (stepY L))) p‖
          = ‖iteratedFDeriv ℝ n (L_fst ∘ monoSum k (stepTau L)) p +
              iteratedFDeriv ℝ n (L_snd ∘ monoSum k (stepY L)) p‖ := rfl
        _ ≤ ‖iteratedFDeriv ℝ n (L_fst ∘ monoSum k (stepTau L)) p‖ +
              ‖iteratedFDeriv ℝ n (L_snd ∘ monoSum k (stepY L)) p‖ := norm_add_le _ _
        _ ≤ ((‖L_fst‖ + 1) * C₁ + (‖L_snd‖ + 1) * C₂) * (Mk k) ^ max E₁ E₂ := by linarith

private theorem summable_exp_neg_Mk_sq_mul_pow (C : ℝ) (hC : 0 < C) (E : ℕ) :
    Summable (fun k => Real.exp (-(Mk k) ^ 2) * (C * (Mk k) ^ E)) := by
  have hgeom : Summable (fun k : ℕ => (C * (Nat.factorial E : ℝ)) * (Real.exp (-1)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
  · exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hC.le (pow_nonneg (Mk_pos k).le E))
  · have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have hk_nat : k ≤ 2 ^ (k + 1) :=
        le_trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
      exact_mod_cast hk_nat
    have hkMk : (k : ℝ) ≤ Mk k := hk2.trans (two_pow_le_Mk k)
    have h2Mk : (2 : ℝ) ≤ Mk k := two_le_Mk k
    have hsq : Mk k + (k : ℝ) ≤ (Mk k) ^ 2 := by nlinarith
    have hexp_le : Real.exp (-(Mk k) ^ 2) ≤ Real.exp (-(Mk k)) * Real.exp (-1) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hpow := pow_mul_exp_neg_le_factorial (Mk_pos k).le E
    calc Real.exp (-(Mk k) ^ 2) * (C * (Mk k) ^ E)
        ≤ (Real.exp (-(Mk k)) * Real.exp (-1) ^ k) * (C * (Mk k) ^ E) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hC.le (pow_nonneg (Mk_pos k).le E))
      _ = C * ((Mk k) ^ E * Real.exp (-(Mk k))) * Real.exp (-1) ^ k := by ring
      _ ≤ C * (Nat.factorial E : ℝ) * Real.exp (-1) ^ k := by
          gcongr

private theorem contDiff_F_imag :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F (Complex.I * (p.1 : ℂ)) p.2) := by
  let L₀ : List (ℝ × ℕ × ℕ × List ℕ) := [(1, 0, 0, [])]
  have hgReal : ∀ k (p : ℝ × ℝ), gReal k p.1 p.2 = Real.exp (-(Mk k) ^ 2) * monoSum k L₀ p := by
    intro k p
    by_cases hp : p.2 = qK k <;> simp [gReal, monoSum, monoEval, L₀, hp]
  let f : ℕ → (ℝ × ℝ) → ℂ := fun k p => Complex.ofRealCLM (gReal k p.1 p.2)
  have hF_eq : (fun p : ℝ × ℝ => F (Complex.I * (p.1 : ℂ)) p.2) = fun p => ∑' k, f k p := by
    funext p
    simp only [F, f, Complex.ofRealCLM_apply, Fk_I_mul_eq]
  rw [hF_eq]
  have hbound : ∀ n : ℕ, ∃ C > 0, ∃ E : ℕ, ∀ k (p : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (f k) p‖ ≤ Real.exp (-(Mk k) ^ 2) * (C * (Mk k) ^ E) := by
    intro n
    obtain ⟨hCD, C, hC, E, hB⟩ := monoSum_contDiff_and_bound n L₀
    refine ⟨C, hC, E, fun k p => ?_⟩
    have hcomp : f k = Complex.ofRealCLM ∘ (fun q : ℝ × ℝ => Real.exp (-(Mk k) ^ 2) • monoSum k L₀ q) := by
      funext q; simp [f, hgReal, smul_eq_mul]
    have hCDk : ContDiff ℝ n (monoSum k L₀) := by simpa using hCD k
    have hsmulCD : ContDiff ℝ n (fun q : ℝ × ℝ => Real.exp (-(Mk k) ^ 2) • monoSum k L₀ q) :=
      hCDk.const_smul (Real.exp (-(Mk k) ^ 2))
    rw [hcomp]
    have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (hsmulCD.contDiffAt) (n := n) le_rfl (x := p)
    rw [Complex.ofRealCLM_norm, one_mul] at h1
    have h2 : iteratedFDeriv ℝ n (fun q : ℝ × ℝ => Real.exp (-(Mk k) ^ 2) • monoSum k L₀ q) p =
        Real.exp (-(Mk k) ^ 2) • iteratedFDeriv ℝ n (monoSum k L₀) p :=
      iteratedFDeriv_const_smul_apply' (hCDk.contDiffAt)
    calc ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ fun q : ℝ × ℝ => Real.exp (-(Mk k) ^ 2) • monoSum k L₀ q) p‖
        ≤ ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => Real.exp (-(Mk k) ^ 2) • monoSum k L₀ q) p‖ := h1
      _ = ‖Real.exp (-(Mk k) ^ 2) • iteratedFDeriv ℝ n (monoSum k L₀) p‖ := by rw [h2]
      _ = Real.exp (-(Mk k) ^ 2) * ‖iteratedFDeriv ℝ n (monoSum k L₀) p‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (-(Mk k) ^ 2) * (C * (Mk k) ^ E) :=
          mul_le_mul_of_nonneg_left (hB k p) (Real.exp_pos _).le
  choose C hC E hB using hbound
  refine contDiff_tsum (v := fun n k => Real.exp (-(Mk k) ^ 2) * (C n * (Mk k) ^ E n))
    (fun k => ?_) (fun n _ => summable_exp_neg_Mk_sq_mul_pow (C n) (hC n) (E n))
    (fun n k p _ => hB n k p)
  rw [contDiff_infty]
  intro n
  have hcomp : f k = Complex.ofRealCLM ∘ (fun q : ℝ × ℝ => Real.exp (-(Mk k) ^ 2) • monoSum k L₀ q) := by
    funext q; simp [f, hgReal, smul_eq_mul]
  rw [hcomp]
  have hCDk : ContDiff ℝ n (monoSum k L₀) := by simpa using (monoSum_contDiff_and_bound n L₀).1 k
  exact Complex.ofRealCLM.contDiff.comp (hCDk.const_smul (Real.exp (-(Mk k) ^ 2)))

private abbrev TagC := Σ d, FieldC d

private def labelValC (a : TagC) : ℂ := toLabelFun a.1 a.2

open Classical in
private def ZC {n : ℕ} (v : Fin n → TagC) : Finset (Fin n) :=
  Finset.univ.filter (fun i => labelValC (v i) = 0)

open Classical in
private def NZC {n : ℕ} (v : Fin n → TagC) : Finset (Fin n) :=
  Finset.univ.filter (fun i => labelValC (v i) ≠ 0)

private def IsPairing {n : ℕ} (S : Finset (Fin n)) (P : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ P, e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S) ∧ ∀ i ∈ S, ∃! e ∈ P, e.1 = i ∨ e.2 = i

open Classical in
private def Pairings {n : ℕ} (S : Finset (Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  Finset.univ.filter (IsPairing S)

private theorem Pairings_empty {n : ℕ} : Pairings (∅ : Finset (Fin n)) = {∅} := by
  ext P
  simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    IsPairing]
  constructor
  · rintro ⟨h1, -⟩
    refine Finset.eq_empty_of_forall_notMem ?_
    intro e he
    exact absurd (h1 e he).2.1 (Finset.notMem_empty _)
  · rintro rfl
    simp

private theorem Pairings_odd_eq_empty {n : ℕ} {S : Finset (Fin n)} (hodd : S.card % 2 = 1) :
    Pairings S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and, IsPairing] at hP
  obtain ⟨h1, h2⟩ := hP
  have hS : S = P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) := by
    ext i
    constructor
    · intro hi
      obtain ⟨e, ⟨he, hie⟩, -⟩ := h2 i hi
      refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
      rcases hie with h | h <;> simp [h]
    · intro hi
      obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hie
      rcases hie with h | h
      · rw [h]; exact (h1 e he).2.1
      · rw [h]; exact (h1 e he).2.2
  have hdisj : (P : Set (Fin n × Fin n)).PairwiseDisjoint
      (fun e => ({e.1, e.2} : Finset (Fin n))) := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr ?_
    intro i hi₁ hi₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hi₂
    have hiS : i ∈ S := by
      rcases hi₁ with h | h
      · rw [h]; exact (h1 e₁ he₁).2.1
      · rw [h]; exact (h1 e₁ he₁).2.2
    obtain ⟨e, ⟨he, hie⟩, huniq⟩ := h2 i hiS
    have h1' : e₁ = e := huniq e₁ ⟨he₁, by rcases hi₁ with h | h <;> simp [h]⟩
    have h2' : e₂ = e := huniq e₂ ⟨he₂, by rcases hi₂ with h | h <;> simp [h]⟩
    exact hne (h1'.trans h2'.symm)
  have hcard : ∀ e ∈ P, ({e.1, e.2} : Finset (Fin n)).card = 2 := by
    intro e he
    exact Finset.card_pair (ne_of_lt (h1 e he).1)
  have hcardS : S.card = P.card * 2 := by
    rw [hS, Finset.card_biUnion hdisj]
    have hs : ∑ e ∈ P, ({e.1, e.2} : Finset (Fin n)).card = ∑ _e ∈ P, (2 : ℕ) :=
      Finset.sum_congr rfl (fun e he => hcard e he)
    rw [hs, Finset.sum_const, nsmul_eq_mul]
    simp
  omega

/-! ## Increment 1a: tube kernel, Euclidean kernel and basic lemmas -/

private def Kt {n : ℕ} (z : Fin n → ℂ) (space : Fin n → Space) (i j : Fin n) : ℂ :=
  Complex.exp (-((1 + ((‖space j - space i‖ ^ 2 : ℝ) : ℂ) - (z j - z i) ^ 2) ^ ((1 / 2 : ℂ)))) *
    (1 + F (z j - z i) (space i 0 + space j 0))

private def KE {n : ℕ} (x : Points n) (i j : Fin n) : ℂ :=
  ((Real.exp (-Real.sqrt (1 + ‖x i - x j‖ ^ 2)) : ℝ) : ℂ) *
    (1 + F (Complex.I * ((time (x j) - time (x i) : ℝ) : ℂ))
      (spatial (x i) 0 + spatial (x j) 0))

private theorem Hk_neg (k : ℕ) (w : ℂ) : Hk k (-w) = Hk k w := by
  unfold Hk
  rw [neg_sq]

private theorem F_neg (w : ℂ) (y : ℝ) : F (-w) y = F w y := by
  unfold F
  exact tsum_congr fun k => by simp only [Fk, Hk_neg]

private theorem KE_symm {n : ℕ} (x : Points n) (i j : Fin n) : KE x i j = KE x j i := by
  unfold KE
  rw [norm_sub_rev (x i) (x j)]
  have hw : ((time (x i) - time (x j) : ℝ) : ℂ) =
      -((time (x j) - time (x i) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hw, mul_neg, F_neg, add_comm (spatial (x j) 0) (spatial (x i) 0)]

private theorem norm_KE_le {n : ℕ} (x : Points n) (i j : Fin n) : ‖KE x i j‖ ≤ 3 / 2 := by
  unfold KE
  rw [norm_mul]
  have hnormExp : ‖((Real.exp (-Real.sqrt (1 + ‖x i - x j‖ ^ 2)) : ℝ) : ℂ)‖ =
      Real.exp (-Real.sqrt (1 + ‖x i - x j‖ ^ 2)) := by
    simp [Complex.norm_exp]
  rw [hnormExp]
  have hexp : Real.exp (-Real.sqrt (1 + ‖x i - x j‖ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [Real.sqrt_nonneg (1 + ‖x i - x j‖ ^ 2)]
  refine le_trans (mul_le_mul hexp (one_add_F_I_mul_bounds (time (x j) - time (x i))
    (spatial (x i) 0 + spatial (x j) 0)).2 (norm_nonneg _) zero_le_one) ?_
  norm_num

private theorem slitPlane_one_add_sub_sq {S : ℝ} (hS : 0 ≤ S) {w : ℂ} (hw : 0 < w.im) :
    (1 + (S : ℂ) - w ^ 2) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have him : (1 + (S : ℂ) - w ^ 2).im = -(2 * w.re * w.im) := by
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, pow_two,
      Complex.mul_im]
    ring
  have hre : (1 + (S : ℂ) - w ^ 2).re = 1 + S - w.re ^ 2 + w.im ^ 2 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, pow_two,
      Complex.mul_re]
    ring
  by_cases hwre : w.re = 0
  · left
    rw [hre, hwre]
    have hsq : (0 : ℝ) < w.im ^ 2 := by positivity
    linarith
  · right
    rw [him]
    intro h
    exact mul_ne_zero hwre (ne_of_gt hw) (by linarith)

private theorem norm_spacetime_sq_eq (u : Spacetime) :
    ‖u‖ ^ 2 = ‖spatial u‖ ^ 2 + (time u) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq u, EuclideanSpace.norm_sq_eq (spatial u)]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    time, spatial, timeAxis, WithLp.ofLp_toLp]
  norm_num
  rfl

private theorem Kt_eq_KE_of_lt {n : ℕ} {x : Points n} (_h : StrictMono fun i => time (x i))
    {i j : Fin n} (_hij : i < j) :
    Kt (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) i j = KE x i j := by
  have hsp : ‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 =
      ‖spatial (x i - x j)‖ ^ 2 := by
    have hs : Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i =
        -(spatial (x i - x j)) := by
      change spatial (x j) - spatial (x i) = -(spatial (x i - x j))
      ext a
      simp [spatial]
    rw [hs, norm_neg]
  have htm : Hierarchy.imaginaryTimes x j - Hierarchy.imaginaryTimes x i =
      Complex.I * ((time (x j) - time (x i) : ℝ) : ℂ) := by
    simp only [Hierarchy.imaginaryTimes]
    push_cast
    ring
  have htm2 : (Hierarchy.imaginaryTimes x j - Hierarchy.imaginaryTimes x i) ^ 2 =
      -((time (x i - x j) : ℂ) ^ 2) := by
    rw [htm]
    have htd : time (x j) - time (x i) = -(time (x i - x j)) := by
      simp [time]
    rw [htd]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  unfold Kt KE
  have hsp0 : Hierarchy.spatialPoints x i 0 + Hierarchy.spatialPoints x j 0 =
      spatial (x i) 0 + spatial (x j) 0 := rfl
  rw [hsp0, hsp, htm2, htm]
  have hbase : 1 + ((‖spatial (x i - x j)‖ ^ 2 : ℝ) : ℂ) - -((time (x i - x j) : ℂ) ^ 2) =
      ((1 + ‖x i - x j‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_spacetime_sq_eq (x i - x j)]
    push_cast
    ring
  rw [hbase]
  have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hcast, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 + ‖x i - x j‖ ^ 2),
    ← Real.sqrt_eq_rpow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

private theorem contDiff_KE {n : ℕ} (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Points n => KE x i j) := by
  let projPt : Fin n → (Points n →L[ℝ] Spacetime) :=
    fun k => PiLp.proj (p := 2) (fun _ : Fin n => Spacetime) k
  let timeCLM : Spacetime →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Axis => ℝ) timeAxis
  let sp0CLM : Spacetime →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (fun _ : Axis => ℝ) (0 : SpaceAxis).castSucc
  have hnormSq : ContDiff ℝ (⊤ : ℕ∞) (fun x : Points n => ‖x i - x j‖ ^ 2) := by
    have hfun : (fun x : Points n => ‖x i - x j‖ ^ 2) =
        fun x => ⟪(projPt i - projPt j) x, (projPt i - projPt j) x⟫_ℝ := by
      funext x
      rw [real_inner_self_eq_norm_sq]
      rfl
    rw [hfun]
    exact ContDiff.inner (𝕜 := ℝ) (projPt i - projPt j).contDiff (projPt i - projPt j).contDiff
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun x : Points n => Real.sqrt (1 + ‖x i - x j‖ ^ 2)) :=
    (contDiff_const.add hnormSq).sqrt (fun x => by positivity)
  have hexp : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Points n => ((Real.exp (-Real.sqrt (1 + ‖x i - x j‖ ^ 2)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hsqrt.neg.exp
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun x : Points n => time (x j) - time (x i)) :=
    (timeCLM.comp (projPt j) - timeCLM.comp (projPt i)).contDiff
  have hsp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Points n => spatial (x i) 0 + spatial (x j) 0) :=
    (sp0CLM.comp (projPt i) + sp0CLM.comp (projPt j)).contDiff
  have hF : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Points n => 1 + F (Complex.I * ((time (x j) - time (x i) : ℝ) : ℂ))
        (spatial (x i) 0 + spatial (x j) 0)) :=
    contDiff_const.add (contDiff_F_imag.comp (ht.prodMk hsp))
  exact hexp.mul hF

private theorem differentiableOn_Kt {n : ℕ} (space : Hierarchy.OPESpacePoints n)
    {i j : Fin n} (hij : i < j) :
    DifferentiableOn ℂ (fun z => Kt z space i j) (Hierarchy.orderedTube n) := by
  intro z hz
  have hzim : 0 < (z j - z i).im := by
    rw [Complex.sub_im, sub_pos]
    exact hz hij
  have hz_diff : DifferentiableAt ℂ (fun z : Fin n → ℂ => z j - z i) z :=
    (differentiableAt_apply j z).sub (differentiableAt_apply i z)
  have harg_diff : DifferentiableAt ℂ
      (fun z : Fin n → ℂ => 1 + ((‖space j - space i‖ ^ 2 : ℝ) : ℂ) - (z j - z i) ^ 2) z :=
    (differentiableAt_const _).sub (hz_diff.pow 2)
  have hslit : 1 + ((‖space j - space i‖ ^ 2 : ℝ) : ℂ) - (z j - z i) ^ 2 ∈ Complex.slitPlane :=
    slitPlane_one_add_sub_sq (sq_nonneg _) hzim
  have hexp : DifferentiableAt ℂ
      (fun z : Fin n → ℂ => Complex.exp
        (-((1 + ((‖space j - space i‖ ^ 2 : ℝ) : ℂ) - (z j - z i) ^ 2) ^ ((1 / 2 : ℂ))))) z :=
    (harg_diff.cpow_const hslit).neg.cexp
  have hF_at : DifferentiableAt ℂ (fun w => F w (space i 0 + space j 0)) (z j - z i) :=
    (differentiableOn_F (space i 0 + space j 0)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzim)
  have hF : DifferentiableAt ℂ
      (fun z : Fin n → ℂ => 1 + F (z j - z i) (space i 0 + space j 0)) z :=
    (hF_at.comp z hz_diff).const_add 1
  exact (hexp.mul hF).differentiableWithinAt

private def corrC {n : ℕ} (_s : Option Unit) (a : Fin n → TagC) (x : Points n) : ℂ :=
  (∏ i ∈ NZC a, labelValC (a i)) * ∑ P ∈ Pairings (ZC a), ∏ e ∈ P, KE x e.1 e.2

private def contC {n : ℕ} (v : Fin n → TagC) (z : Fin n → ℂ) (space : Fin n → Space) : ℂ :=
  (∏ i ∈ NZC v, labelValC (v i)) * ∑ P ∈ Pairings (ZC v), ∏ e ∈ P, Kt z space e.1 e.2

private def TC : Hierarchy CTriv where
  H := HC
  labels := LabC
  theory := theoryC
  Field := FieldC
  fieldAdd := fieldAddC
  fieldSpace := fieldSpaceC
  fieldFinite := fieldFiniteC
  toLabel := toLabelFun
  project := projectC
  Character := Unit
  characterMetric := inferInstance
  characterSets := inferInstance
  characterBorel := inferInstance
  characterCompact := inferInstance
  phaseMeasure := Measure.dirac ()
  selected := ()
  correlation := corrC
  continuation := contC
  Channel := fun _ => PEmpty
  finiteChannels := fun _ => inferInstance
  actor := fun _ => PEmpty.elim
  coefficient := fun _ _ c _ _ => PEmpty.elim c
  centeredTrace := (0 : FieldC 4)

private theorem unitDirac_prob : IsProbabilityMeasure (Measure.dirac () : Measure Unit) := by
  refine ⟨?_⟩
  rw [Measure.dirac_apply' () MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ ()),
    Pi.one_apply]

private theorem unitDirac_open_pos (U : Set Unit) (hU : IsOpen U) (hne : U.Nonempty) :
    (Measure.dirac () : Measure Unit) U ≠ 0 := by
  obtain ⟨u, hu⟩ := hne
  have h0 : () ∈ U := by rwa [Subsingleton.elim () u]
  rw [Measure.dirac_apply' () hU.measurableSet, Set.indicator_of_mem h0]
  exact one_ne_zero

private theorem unitDirac_integral {n : ℕ} (a : Fin n → TagC) (x : Points n) :
    (∫ i, corrC (some i) a x ∂(Measure.dirac () : Measure Unit)) = corrC none a x := by
  rw [integral_dirac]
  rfl

private theorem contDiff_finset_prod {ι : Type*} {n : ℕ} [DecidableEq ι] (S : Finset ι)
    (f : ι → Points n → ℂ) (hf : ∀ i ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∏ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : (fun x : Points n => ∏ i ∈ (∅ : Finset ι), f i x) = fun _ => (1 : ℂ) := by
      funext x; simp
    rw [h1]
    exact contDiff_const
  | @insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x : Points n => ∏ i ∈ insert a s, f i x)
        = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; rw [Finset.prod_insert ha]
    rw [heq]
    exact ha'.mul hs'

private theorem diffWithinAt_finset_prod {ι : Type*} {n : ℕ} [DecidableEq ι] (S : Finset ι)
    (f : ι → (Fin n → ℂ) → ℂ) (s : Set (Fin n → ℂ)) (z : Fin n → ℂ)
    (hf : ∀ i ∈ S, DifferentiableWithinAt ℂ (f i) s z) :
    DifferentiableWithinAt ℂ (fun w => ∏ i ∈ S, f i w) s z := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : (fun w : Fin n → ℂ => ∏ i ∈ (∅ : Finset ι), f i w) = fun _ => (1 : ℂ) := by
      funext w; simp
    rw [h1]
    exact differentiableWithinAt_const (1 : ℂ)
  | @insert a t ha ih =>
    have ha' := hf a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun w : Fin n → ℂ => ∏ i ∈ insert a t, f i w)
        = fun w => f a w * ∏ i ∈ t, f i w := by
      funext w; rw [Finset.prod_insert ha]
    rw [heq]
    exact ha'.mul ht'

private theorem diffWithinAt_finset_sum {ι : Type*} {n : ℕ} [DecidableEq ι] (S : Finset ι)
    (f : ι → (Fin n → ℂ) → ℂ) (s : Set (Fin n → ℂ)) (z : Fin n → ℂ)
    (hf : ∀ i ∈ S, DifferentiableWithinAt ℂ (f i) s z) :
    DifferentiableWithinAt ℂ (fun w => ∑ i ∈ S, f i w) s z := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : (fun w : Fin n → ℂ => ∑ i ∈ (∅ : Finset ι), f i w) = fun _ => (0 : ℂ) := by
      funext w; simp
    rw [h1]
    exact differentiableWithinAt_const (0 : ℂ)
  | @insert a t ha ih =>
    have ha' := hf a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun w : Fin n → ℂ => ∑ i ∈ insert a t, f i w)
        = fun w => f a w + ∑ i ∈ t, f i w := by
      funext w; rw [Finset.sum_insert ha]
    rw [heq]
    exact ha'.add ht'

private theorem corrC_smooth (s : Option Unit) {n : ℕ} (a : Fin n → TagC) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (corrC s a) (WilsonFamily.separated n) := by
  have hmain : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Points n =>
      (∏ i ∈ NZC a, labelValC (a i)) * ∑ P ∈ Pairings (ZC a), ∏ e ∈ P, KE x e.1 e.2) :=
    contDiff_const.mul (ContDiff.sum fun P _ =>
      contDiff_finset_prod P (fun e x => KE x e.1 e.2) fun e _ => contDiff_KE e.1 e.2)
  exact hmain.contDiffOn

private theorem contC_analytic {n : ℕ} (v : Fin n → TagC) (space : Hierarchy.OPESpacePoints n) :
    DifferentiableOn ℂ (fun z => contC v z space) (Hierarchy.orderedTube n) := by
  classical
  dsimp [contC]
  intro z hz
  have hconst : DifferentiableWithinAt ℂ
      (fun _ : Fin n → ℂ => ∏ i ∈ NZC v, labelValC (v i)) (Hierarchy.orderedTube n) z :=
    differentiableWithinAt_const _
  refine hconst.mul ?_
  refine diffWithinAt_finset_sum (Pairings (ZC v))
    (fun P w => ∏ e ∈ P, Kt w space e.1 e.2) (Hierarchy.orderedTube n) z fun P hP => ?_
  refine diffWithinAt_finset_prod P (fun e w => Kt w space e.1 e.2)
    (Hierarchy.orderedTube n) z fun e he => ?_
  unfold Pairings at hP
  exact differentiableOn_Kt space ((Finset.mem_filter.mp hP).2.1 e he).1 z hz

private theorem contC_root {n : ℕ} (v : Fin n → TagC) (x : Points n)
    (h : StrictMono fun i => time (x i)) :
    contC v (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) =
      corrC (some ()) v x := by
  classical
  dsimp [contC, corrC]
  congr 1
  refine Finset.sum_congr rfl fun P hP => Finset.prod_congr rfl fun e he => ?_
  unfold Pairings at hP
  exact Kt_eq_KE_of_lt h ((Finset.mem_filter.mp hP).2.1 e he).1

private theorem TC_normalized : IsProbabilityMeasure TC.phaseMeasure :=
  unitDirac_prob

private theorem TC_fullSupport : TC.phaseMeasure.IsOpenPosMeasure :=
  ⟨fun U hU hne => unitDirac_open_pos U hU hne⟩

private theorem TC_smooth (s : Option TC.Character) {n : ℕ} (a : Fin n → TC.Tag) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (TC.correlation s a) (WilsonFamily.separated n) :=
  corrC_smooth s a

private theorem TC_characterContinuity {n : ℕ} (a : Fin n → TC.Tag) (x : Points n)
    (_h : x ∈ WilsonFamily.separated n) :
    Continuous (fun i => TC.correlation (some i) a x) := by
  dsimp [TC, corrC]; exact continuous_const

private theorem TC_mixture {n : ℕ} (a : Fin n → TC.Tag) (x : Points n)
    (_h : x ∈ WilsonFamily.separated n) :
    (∫ i, TC.correlation (some i) a x ∂TC.phaseMeasure) = TC.correlation none a x :=
  unitDirac_integral a x

private theorem TC_analytic {n : ℕ} (v : Fin n → TC.Tag) (space : Hierarchy.OPESpacePoints n) :
    DifferentiableOn ℂ (fun z => TC.continuation v z space) (Hierarchy.orderedTube n) :=
  contC_analytic v space

private theorem TC_root {n : ℕ} (v : Fin n → TC.Tag) (x : Points n)
    (h : StrictMono fun i => time (x i)) :
    TC.continuation v (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) =
      TC.correlation (some TC.selected) v x :=
  contC_root v x h

private def permEdge {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Fin n × Fin n) : Fin n × Fin n :=
  if p e.1 < p e.2 then (p e.1, p e.2) else (p e.2, p e.1)

private def permPairing {n : ℕ} (p : Equiv.Perm (Fin n))
    (P : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  P.image (permEdge p)

private theorem permEdge_eq_or {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :
    permEdge p e = (p e.1, p e.2) ∨ permEdge p e = (p e.2, p e.1) := by
  unfold permEdge
  split_ifs <;> simp

private theorem permEdge_lt {n : ℕ} (p : Equiv.Perm (Fin n)) {e : Fin n × Fin n}
    (h : e.1 < e.2) : (permEdge p e).1 < (permEdge p e).2 := by
  unfold permEdge
  split_ifs with hlt
  · exact hlt
  · have hne : p e.2 ≠ p e.1 := fun hh => ne_of_lt h (p.injective hh.symm)
    exact lt_of_le_of_ne (le_of_not_gt hlt) hne

private theorem permEdge_symm_self {n : ℕ} (p : Equiv.Perm (Fin n)) {e : Fin n × Fin n}
    (h : e.1 < e.2) : permEdge p.symm (permEdge p e) = e := by
  by_cases hlt : p e.1 < p e.2
  · have hinner : permEdge p e = (p e.1, p e.2) := by
      unfold permEdge; exact if_pos hlt
    rw [hinner]
    have houter : p.symm (p e.1) < p.symm (p e.2) := by simpa using h
    unfold permEdge
    rw [if_pos houter]
    simp
  · have hgt : p e.2 < p e.1 := by
      have hne : p e.1 ≠ p e.2 := fun hh => ne_of_lt h (p.injective hh)
      exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
    have hinner : permEdge p e = (p e.2, p e.1) := by
      unfold permEdge; exact if_neg hlt
    rw [hinner]
    have houter : ¬ (p.symm (p e.2) < p.symm (p e.1)) := by
      simpa using (not_lt.mpr (le_of_lt h) : ¬ e.2 < e.1)
    unfold permEdge
    rw [if_neg houter]
    simp

private theorem KE_comp_perm {n : ℕ} (x : Points n) (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    KE (WithLp.toLp 2 (x.ofLp ∘ p)) i j = KE x (p i) (p j) := by
  unfold KE
  simp only [Function.comp_apply]

private theorem KE_permEdge {n : ℕ} (x : Points n) (p : Equiv.Perm (Fin n))
    (e : Fin n × Fin n) :
    KE x (permEdge p e).1 (permEdge p e).2 = KE x (p e.1) (p e.2) := by
  unfold permEdge
  split_ifs with hlt
  · rfl
  · exact KE_symm x (p e.2) (p e.1)

private theorem mem_ZC_comp_iff {n : ℕ} (a : Fin n → TagC) (p : Equiv.Perm (Fin n))
    (i : Fin n) : i ∈ ZC (a ∘ p) ↔ p i ∈ ZC a := by
  unfold ZC
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]

private theorem mem_NZC_comp_iff {n : ℕ} (a : Fin n → TagC) (p : Equiv.Perm (Fin n))
    (i : Fin n) : i ∈ NZC (a ∘ p) ↔ p i ∈ NZC a := by
  unfold NZC
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]

private theorem isPairing_permPairing {n : ℕ} (p : Equiv.Perm (Fin n))
    {S T : Finset (Fin n)} (hST : ∀ i, i ∈ S ↔ p i ∈ T)
    {P : Finset (Fin n × Fin n)} (hP : IsPairing S P) :
    IsPairing T (permPairing p P) := by
  classical
  obtain ⟨h1, h2⟩ := hP
  constructor
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
    refine ⟨permEdge_lt p (h1 e he).1, ?_, ?_⟩
    · rcases permEdge_eq_or p e with h | h
      · rw [h]; exact (hST e.1).mp (h1 e he).2.1
      · rw [h]; exact (hST e.2).mp (h1 e he).2.2
    · rcases permEdge_eq_or p e with h | h
      · rw [h]; exact (hST e.2).mp (h1 e he).2.2
      · rw [h]; exact (hST e.1).mp (h1 e he).2.1
  · intro k hk
    have hkS : p.symm k ∈ S := (hST (p.symm k)).mpr (by simpa using hk)
    obtain ⟨e, ⟨heP, hke⟩, huniq⟩ := h2 (p.symm k) hkS
    have hf_mem : permEdge p e ∈ permPairing p P :=
      Finset.mem_image.mpr ⟨e, heP, rfl⟩
    have hf_end : (permEdge p e).1 = k ∨ (permEdge p e).2 = k := by
      rcases permEdge_eq_or p e with h | h
      · rw [h]
        rcases hke with hke | hke
        · left; rw [hke, Equiv.apply_symm_apply]
        · right; rw [hke, Equiv.apply_symm_apply]
      · rw [h]
        rcases hke with hke | hke
        · right; rw [hke, Equiv.apply_symm_apply]
        · left; rw [hke, Equiv.apply_symm_apply]
    refine ⟨permEdge p e, ⟨hf_mem, hf_end⟩, ?_⟩
    intro f' ⟨hf'mem, hf'end⟩
    rcases Finset.mem_image.mp hf'mem with ⟨e', he'P, rfl⟩
    have h'e : e'.1 = p.symm k ∨ e'.2 = p.symm k := by
      rcases permEdge_eq_or p e' with h | h
      · rw [h] at hf'end
        simp only [Prod.fst, Prod.snd] at hf'end
        rcases hf'end with hk' | hk'
        · left; rw [← hk']; exact (Equiv.symm_apply_apply p e'.1).symm
        · right; rw [← hk']; exact (Equiv.symm_apply_apply p e'.2).symm
      · rw [h] at hf'end
        simp only [Prod.fst, Prod.snd] at hf'end
        rcases hf'end with hk' | hk'
        · right; rw [← hk']; exact (Equiv.symm_apply_apply p e'.2).symm
        · left; rw [← hk']; exact (Equiv.symm_apply_apply p e'.1).symm
    have hEq : e' = e := huniq e' ⟨he'P, h'e⟩
    rw [hEq]

private theorem permPairing_cancel_left {n : ℕ} (p : Equiv.Perm (Fin n))
    (P : Finset (Fin n × Fin n)) (h : ∀ e ∈ P, e.1 < e.2) :
    permPairing p.symm (permPairing p P) = P := by
  ext e
  simp only [permPairing, Finset.mem_image]
  constructor
  · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩
    rw [permEdge_symm_self p (h f hf)]
    exact hf
  · intro hf
    exact ⟨permEdge p e, ⟨e, hf, rfl⟩, permEdge_symm_self p (h e hf)⟩

private theorem permPairing_cancel_right {n : ℕ} (p : Equiv.Perm (Fin n))
    (Q : Finset (Fin n × Fin n)) (h : ∀ e ∈ Q, e.1 < e.2) :
    permPairing p (permPairing p.symm Q) = Q := by
  simpa using permPairing_cancel_left (p := p.symm) Q h

private theorem prod_KE_permPairing {n : ℕ} (x : Points n) (p : Equiv.Perm (Fin n))
    (P : Finset (Fin n × Fin n)) (hP : ∀ e ∈ P, e.1 < e.2) :
    ∏ e ∈ P, KE (WithLp.toLp 2 (x.ofLp ∘ p)) e.1 e.2 =
      ∏ e' ∈ permPairing p P, KE x e'.1 e'.2 := by
  classical
  refine Finset.prod_bij (fun e _ => permEdge p e) ?_ ?_ ?_ ?_
  · intro e he
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  · intro e1 he1 e2 he2 heq
    rw [← permEdge_symm_self p (hP e1 he1), ← permEdge_symm_self p (hP e2 he2)]
    exact congrArg (permEdge p.symm) heq
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
    exact ⟨e, he, rfl⟩
  · intro e he
    rw [KE_comp_perm x p e.1 e.2, KE_permEdge x p e]

private theorem prod_NZC_comp_perm {n : ℕ} (a : Fin n → TagC) (p : Equiv.Perm (Fin n)) :
    ∏ j ∈ NZC (a ∘ p), labelValC (a (p j)) = ∏ j ∈ NZC a, labelValC (a j) := by
  classical
  refine Finset.prod_bij (fun j _ => p j) ?_ ?_ ?_ ?_
  · intro j hj
    exact (mem_NZC_comp_iff a p j).mp hj
  · intro j1 _ j2 _ h
    exact p.injective h
  · intro k hk
    refine ⟨p.symm k, ?_, ?_⟩
    · exact (mem_NZC_comp_iff a p (p.symm k)).mpr (by simpa using hk)
    · exact Equiv.apply_symm_apply p k
  · intro j hj
    rfl

private theorem sum_Pairings_comp_perm {n : ℕ} (x : Points n) (a : Fin n → TagC)
    (p : Equiv.Perm (Fin n)) :
    ∑ P ∈ Pairings (ZC (a ∘ p)), ∏ e ∈ P, KE (WithLp.toLp 2 (x.ofLp ∘ p)) e.1 e.2 =
      ∑ P ∈ Pairings (ZC a), ∏ e ∈ P, KE x e.1 e.2 := by
  classical
  refine Finset.sum_bij (fun P _ => permPairing p P) ?_ ?_ ?_ ?_
  · intro P hP
    unfold Pairings at hP ⊢
    rw [Finset.mem_filter] at hP ⊢
    exact ⟨Finset.mem_univ _, isPairing_permPairing p
      (fun i => mem_ZC_comp_iff a p i) hP.2⟩
  · intro P1 hP1 P2 hP2 heq
    unfold Pairings at hP1 hP2
    rw [Finset.mem_filter] at hP1 hP2
    have c1 := permPairing_cancel_left p P1 (fun e he => (hP1.2.1 e he).1)
    have c2 := permPairing_cancel_left p P2 (fun e he => (hP2.2.1 e he).1)
    rw [← c1, ← c2, heq]
  · intro Q hQ
    unfold Pairings at hQ
    rw [Finset.mem_filter] at hQ
    refine ⟨permPairing p.symm Q, ?_, ?_⟩
    · unfold Pairings
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, isPairing_permPairing p.symm ?_ hQ.2⟩
      intro i
      rw [mem_ZC_comp_iff a p (p.symm i), Equiv.apply_symm_apply]
    · exact permPairing_cancel_right p Q (fun e he => (hQ.2.1 e he).1)
  · intro P hP
    unfold Pairings at hP
    rw [Finset.mem_filter] at hP
    rw [prod_KE_permPairing x p P (fun e he => (hP.2.1 e he).1)]

private theorem TC_permutation (s : Option TC.Character) {n : ℕ} (a : Fin n → TC.Tag)
    (x : Points n) (hx : x ∈ WilsonFamily.separated n) (p : Equiv.Perm (Fin n)) :
    TC.correlation s (a ∘ p) (WithLp.toLp 2 (x.ofLp ∘ p)) = TC.correlation s a x := by
  classical
  dsimp [TC, corrC]
  rw [prod_NZC_comp_perm a p, sum_Pairings_comp_perm x a p]

/-! ## Increment M5c-1: clustering at rate one for `TC` -/

private def liftA {m n : ℕ} (e : Fin m × Fin m) : Fin (m + n) × Fin (m + n) :=
  (Fin.castAdd n e.1, Fin.castAdd n e.2)

private def liftB {m n : ℕ} (e : Fin n × Fin n) : Fin (m + n) × Fin (m + n) :=
  (Fin.natAdd m e.1, Fin.natAdd m e.2)

private def downA {m n : ℕ} (hm : 0 < m) (k : Fin (m + n)) : Fin m :=
  if h : k.val < m then ⟨k.val, h⟩ else ⟨0, hm⟩

private def downB {m n : ℕ} (hn : 0 < n) (k : Fin (m + n)) : Fin n :=
  if h : m ≤ k.val then ⟨k.val - m, by have hk := k.isLt; omega⟩ else ⟨0, hn⟩

private def downEA {m n : ℕ} (hm : 0 < m) (e : Fin (m + n) × Fin (m + n)) : Fin m × Fin m :=
  (downA hm e.1, downA hm e.2)

private def downEB {m n : ℕ} (hn : 0 < n) (e : Fin (m + n) × Fin (m + n)) : Fin n × Fin n :=
  (downB hn e.1, downB hn e.2)

private theorem liftA_inj {m n : ℕ} : Function.Injective (liftA (m := m) (n := n)) := by
  intro e e' h
  have h1v := congrArg (fun p : Fin (m + n) × Fin (m + n) => p.1.val) h
  have h2v := congrArg (fun p : Fin (m + n) × Fin (m + n) => p.2.val) h
  exact Prod.ext (Fin.ext h1v) (Fin.ext h2v)

private theorem liftB_inj {m n : ℕ} : Function.Injective (liftB (m := m) (n := n)) := by
  intro e e' h
  have h1v := congrArg (fun p : Fin (m + n) × Fin (m + n) => p.1.val) h
  have h2v := congrArg (fun p : Fin (m + n) × Fin (m + n) => p.2.val) h
  dsimp [liftB] at h1v h2v
  exact Prod.ext (Fin.ext (Nat.add_left_cancel h1v)) (Fin.ext (Nat.add_left_cancel h2v))

private theorem downA_liftA {m n : ℕ} (hm : 0 < m) (i : Fin m) :
    downA (n := n) hm (Fin.castAdd n i) = i := by
  apply Fin.ext
  have hval : (Fin.castAdd n i).val = i.val := rfl
  have h : (Fin.castAdd n i).val < m := by rw [hval]; exact i.isLt
  simp only [downA, dif_pos h]
  rw [hval]

private theorem downB_liftB {m n : ℕ} (hn : 0 < n) (j : Fin n) :
    downB (m := m) hn (Fin.natAdd m j) = j := by
  apply Fin.ext
  have hval : (Fin.natAdd m j).val = m + j.val := rfl
  have h : m ≤ (Fin.natAdd m j).val := by rw [hval]; omega
  simp only [downB, dif_pos h]
  rw [hval]
  omega

private theorem downEA_liftA {m n : ℕ} (hm : 0 < m) (e : Fin m × Fin m) :
    downEA (n := n) hm (liftA (n := n) e) = e := by
  apply Prod.ext
  · exact downA_liftA hm e.1
  · exact downA_liftA hm e.2

private theorem downEB_liftB {m n : ℕ} (hn : 0 < n) (e : Fin n × Fin n) :
    downEB (m := m) hn (liftB (m := m) e) = e := by
  apply Prod.ext
  · exact downB_liftB hn e.1
  · exact downB_liftB hn e.2

private theorem liftA_downEA {m n : ℕ} (hm : 0 < m) (e : Fin (m + n) × Fin (m + n))
    (h1 : e.1.val < m) (h2 : e.2.val < m) :
    liftA (n := n) (downEA (n := n) hm e) = e := by
  apply Prod.ext
  · exact Fin.ext (by simp only [liftA, downEA, downA, dif_pos h1]; rfl)
  · exact Fin.ext (by simp only [liftA, downEA, downA, dif_pos h2]; rfl)

private theorem liftB_downEB {m n : ℕ} (hn : 0 < n) (e : Fin (m + n) × Fin (m + n))
    (h1 : m ≤ e.1.val) (h2 : m ≤ e.2.val) :
    liftB (m := m) (downEB (m := m) hn e) = e := by
  apply Prod.ext
  · apply Fin.ext
    have hb : (downB hn e.1).val = e.1.val - m := by simp only [downB, dif_pos h1]
    show m + (downB hn e.1).val = e.1.val
    rw [hb]; omega
  · apply Fin.ext
    have hb : (downB hn e.2).val = e.2.val - m := by simp only [downB, dif_pos h2]
    show m + (downB hn e.2).val = e.2.val
    rw [hb]; omega

private theorem joinPoints_shift_castAdd {m n : ℕ} (x : Points m) (y : Points n)
    (s : Spacetime) (i : Fin m) :
    (joinPoints x (shiftPoints y s)) (Fin.castAdd n i) = x i := by
  simp [joinPoints, shiftPoints]

private theorem joinPoints_shift_natAdd {m n : ℕ} (x : Points m) (y : Points n)
    (s : Spacetime) (j : Fin n) :
    (joinPoints x (shiftPoints y s)) (Fin.natAdd m j) = y j + s := by
  simp [joinPoints, shiftPoints]

private theorem KE_joinPoints_castAdd {m n : ℕ} (x : Points m) (y : Points n)
    (s : Spacetime) (i i' : Fin m) :
    KE (joinPoints x (shiftPoints y s)) (Fin.castAdd n i) (Fin.castAdd n i') = KE x i i' := by
  unfold KE
  rw [joinPoints_shift_castAdd, joinPoints_shift_castAdd]

private theorem KE_joinPoints_natAdd {m n : ℕ} (x : Points m) (y : Points n)
    (s : Spacetime) (j j' : Fin n) :
    KE (joinPoints x (shiftPoints y s)) (Fin.natAdd m j) (Fin.natAdd m j') =
      KE (shiftPoints y s) j j' := by
  have hL : ∀ k : Fin n,
      (joinPoints x (shiftPoints y s)).ofLp (Fin.natAdd m k) =
        (shiftPoints y s).ofLp k := fun k => by simp [joinPoints, shiftPoints]
  unfold KE
  rw [hL j, hL j']

private theorem castAdd_inj {m n : ℕ} :
    Function.Injective (Fin.castAdd n : Fin m → Fin (m + n)) := by
  intro i i' h
  exact Fin.ext (congrArg (fun k : Fin (m + n) => k.val) h)

private theorem natAdd_inj {m n : ℕ} :
    Function.Injective (Fin.natAdd m : Fin n → Fin (m + n)) := by
  intro j j' h
  apply Fin.ext
  have hval : m + j.val = m + j'.val :=
    congrArg (fun k : Fin (m + n) => k.val) h
  omega

private theorem fin_eq_castAdd_or_natAdd {m n : ℕ} (k : Fin (m + n)) :
    (∃ i : Fin m, Fin.castAdd n i = k) ∨ (∃ j : Fin n, Fin.natAdd m j = k) := by
  by_cases h : k.val < m
  · left
    exact ⟨⟨k.val, h⟩, Fin.ext rfl⟩
  · right
    refine ⟨⟨k.val - m, by have hk := k.isLt; omega⟩, Fin.ext ?_⟩
    have hk := k.isLt
    simp only [Fin.val_natAdd]
    omega

private theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have hval : i.val = m + j.val :=
    congrArg (fun k : Fin (m + n) => k.val) h
  have hlt := i.isLt
  omega

private theorem filter_append_aux {m n : ℕ} (a : Fin m → TagC) (b : Fin n → TagC)
    (p : TagC → Prop) [DecidablePred p] :
    Finset.univ.filter (fun k : Fin (m + n) => p ((Fin.append a b) k)) =
      (Finset.univ.filter (fun i : Fin m => p (a i))).image (Fin.castAdd n) ∪
        (Finset.univ.filter (fun j : Fin n => p (b j))).image (Fin.natAdd m) := by
  classical
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hk
    rcases fin_eq_castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · left; exact ⟨i, by simpa using hk, rfl⟩
    · right; exact ⟨j, by simpa using hk, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · simpa using hi
    · simpa using hj

private theorem ZC_append {m n : ℕ} (a : Fin m → TagC) (b : Fin n → TagC) :
    ZC (Fin.append a b) =
      (ZC a).image (Fin.castAdd n) ∪ (ZC b).image (Fin.natAdd m) := by
  classical
  simpa [ZC] using filter_append_aux a b (fun t : TagC => labelValC t = 0)

private theorem NZC_append {m n : ℕ} (a : Fin m → TagC) (b : Fin n → TagC) :
    NZC (Fin.append a b) =
      (NZC a).image (Fin.castAdd n) ∪ (NZC b).image (Fin.natAdd m) := by
  classical
  simpa [NZC] using filter_append_aux a b (fun t : TagC => labelValC t ≠ 0)

private theorem mem_ZC_append_castAdd_iff {m n : ℕ} {a : Fin m → TagC} {b : Fin n → TagC}
    (i : Fin m) : Fin.castAdd n i ∈ ZC (Fin.append a b) ↔ i ∈ ZC a := by
  simp [ZC]

private theorem mem_ZC_append_natAdd_iff {m n : ℕ} {a : Fin m → TagC} {b : Fin n → TagC}
    (j : Fin n) : Fin.natAdd m j ∈ ZC (Fin.append a b) ↔ j ∈ ZC b := by
  simp [ZC]

private theorem prod_NZC_append {m n : ℕ} (a : Fin m → TagC) (b : Fin n → TagC) :
    (∏ k ∈ NZC (Fin.append a b), labelValC ((Fin.append a b) k)) =
      (∏ i ∈ NZC a, labelValC (a i)) * (∏ j ∈ NZC b, labelValC (b j)) := by
  classical
  rw [NZC_append]
  have hdisj : Disjoint ((NZC a).image (Fin.castAdd n)) ((NZC b).image (Fin.natAdd m)) := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    rcases Finset.mem_image.mp hkA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hkB with ⟨j, _, hjeq⟩
    exact castAdd_ne_natAdd i j hjeq.symm
  rw [Finset.prod_union hdisj]
  congr 1
  · have hinj : Set.InjOn (Fin.castAdd n) ((NZC a : Finset (Fin m)) : Set (Fin m)) :=
      fun i _ i' _ h => castAdd_inj h
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl (fun i _ => by simp)
  · have hinj : Set.InjOn (Fin.natAdd m) ((NZC b : Finset (Fin n)) : Set (Fin n)) :=
      fun j _ j' _ h => natAdd_inj h
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl (fun j _ => by simp)

private def splitPred {m n : ℕ} (e : Fin (m + n) × Fin (m + n)) : Prop :=
  (e.1.val < m ∧ e.2.val < m) ∨ (m ≤ e.1.val ∧ m ≤ e.2.val)

open Classical in
private def splitP {m n : ℕ} (a : Fin m → TagC) (b : Fin n → TagC) :
    Finset (Finset (Fin (m + n) × Fin (m + n))) :=
  (Pairings (ZC (Fin.append a b))).filter (fun P => ∀ e ∈ P, splitPred (m := m) (n := n) e)

open Classical in
private def crossP {m n : ℕ} (a : Fin m → TagC) (b : Fin n → TagC) :
    Finset (Finset (Fin (m + n) × Fin (m + n))) :=
  (Pairings (ZC (Fin.append a b))).filter
    (fun P => ¬ ∀ e ∈ P, splitPred (m := m) (n := n) e)

private def combinePair {m n : ℕ} (Pa : Finset (Fin m × Fin m)) (Pb : Finset (Fin n × Fin n)) :
    Finset (Fin (m + n) × Fin (m + n)) :=
  Pa.image (liftA (m := m) (n := n)) ∪ Pb.image (liftB (m := m) (n := n))

private theorem liftA_mem_combinePair_iff {m n : ℕ}
    (Pa : Finset (Fin m × Fin m)) (Pb : Finset (Fin n × Fin n)) (e : Fin m × Fin m) :
    liftA (n := n) e ∈ combinePair Pa Pb ↔ e ∈ Pa := by
  unfold combinePair
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨e', he', h⟩ | ⟨f, _, h⟩)
    · have heq : e' = e := liftA_inj h
      rw [heq] at he'
      exact he'
    · exfalso
      have h2 : Fin.castAdd n e.1 = Fin.natAdd m f.1 := by
        simpa [liftA, liftB] using
          (congrArg (fun p : Fin (m + n) × Fin (m + n) => p.1) h).symm
      exact castAdd_ne_natAdd e.1 f.1 h2
  · intro he
    exact Or.inl ⟨e, he, rfl⟩

private theorem liftB_mem_combinePair_iff {m n : ℕ}
    (Pa : Finset (Fin m × Fin m)) (Pb : Finset (Fin n × Fin n)) (f : Fin n × Fin n) :
    liftB (m := m) f ∈ combinePair Pa Pb ↔ f ∈ Pb := by
  unfold combinePair
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨e', _, h⟩ | ⟨f', hf', h⟩)
    · exfalso
      have h2 : Fin.castAdd n e'.1 = Fin.natAdd m f.1 := by
        simpa [liftA, liftB] using
          (congrArg (fun p : Fin (m + n) × Fin (m + n) => p.1) h)
      exact castAdd_ne_natAdd e'.1 f.1 h2
    · have heq : f' = f := liftB_inj h
      rw [heq] at hf'
      exact hf'
  · intro hf
    exact Or.inr ⟨f, hf, rfl⟩

private theorem combinePair_inj {m n : ℕ}
    {Pa Pa' : Finset (Fin m × Fin m)} {Pb Pb' : Finset (Fin n × Fin n)}
    (h : combinePair Pa Pb = combinePair Pa' Pb') : Pa = Pa' ∧ Pb = Pb' := by
  constructor
  · ext e
    rw [← liftA_mem_combinePair_iff Pa Pb e, h, liftA_mem_combinePair_iff Pa' Pb' e]
  · ext f
    rw [← liftB_mem_combinePair_iff Pa Pb f, h, liftB_mem_combinePair_iff Pa' Pb' f]

private theorem splitPred_liftA {m n : ℕ} (e : Fin m × Fin m) :
    splitPred (m := m) (n := n) (liftA (n := n) e) := by
  left
  exact ⟨e.1.isLt, e.2.isLt⟩

private theorem splitPred_liftB {m n : ℕ} (f : Fin n × Fin n) :
    splitPred (m := m) (n := n) (liftB (m := m) f) := by
  right
  constructor <;> simp [liftB] <;> omega

private theorem liftA_incident_natAdd_false {m n : ℕ} (j : Fin n) (eA : Fin m × Fin m) :
    ¬ ((liftA (n := n) eA).1 = Fin.natAdd m j ∨
        (liftA (n := n) eA).2 = Fin.natAdd m j) := by
  rintro (h | h)
  · have h2 : Fin.castAdd n eA.1 = Fin.natAdd m j := by simpa [liftA] using h
    exact castAdd_ne_natAdd eA.1 j h2
  · have h2 : Fin.castAdd n eA.2 = Fin.natAdd m j := by simpa [liftA] using h
    exact castAdd_ne_natAdd eA.2 j h2

private theorem liftB_incident_castAdd_false {m n : ℕ} (i : Fin m) (eB : Fin n × Fin n) :
    ¬ ((liftB (m := m) eB).1 = Fin.castAdd n i ∨
        (liftB (m := m) eB).2 = Fin.castAdd n i) := by
  rintro (h | h)
  · have h2 : Fin.natAdd m eB.1 = Fin.castAdd n i := by simpa [liftB] using h
    exact castAdd_ne_natAdd i eB.1 h2.symm
  · have h2 : Fin.natAdd m eB.2 = Fin.castAdd n i := by simpa [liftB] using h
    exact castAdd_ne_natAdd i eB.2 h2.symm

private theorem prod_KE_combinePair {m n : ℕ} (x : Points m) (y : Points n) (s : Spacetime)
    (Pa : Finset (Fin m × Fin m)) (Pb : Finset (Fin n × Fin n)) :
    ∏ e ∈ combinePair Pa Pb, KE (joinPoints x (shiftPoints y s)) e.1 e.2 =
      (∏ e ∈ Pa, KE x e.1 e.2) * (∏ e ∈ Pb, KE (shiftPoints y s) e.1 e.2) := by
  classical
  have hdisj : Disjoint (Pa.image (liftA (m := m) (n := n)))
      (Pb.image (liftB (m := m) (n := n))) := by
    rw [Finset.disjoint_left]
    intro e hA hB
    rcases Finset.mem_image.mp hA with ⟨eA, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨eB, _, h⟩
    have h2 : Fin.castAdd n eA.1 = Fin.natAdd m eB.1 := by
      simpa [liftA, liftB] using
        (congrArg (fun p : Fin (m + n) × Fin (m + n) => p.1) h).symm
    exact castAdd_ne_natAdd eA.1 eB.1 h2
  unfold combinePair
  rw [Finset.prod_union hdisj]
  congr 1
  · have hinjA : Set.InjOn (liftA (m := m) (n := n))
        ((Pa : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)) :=
      fun _ _ _ _ h => liftA_inj h
    rw [Finset.prod_image hinjA]
    refine Finset.prod_congr rfl ?_
    intro e _
    exact KE_joinPoints_castAdd x y s e.1 e.2
  · have hinjB : Set.InjOn (liftB (m := m) (n := n))
        ((Pb : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) :=
      fun _ _ _ _ h => liftB_inj h
    rw [Finset.prod_image hinjB]
    refine Finset.prod_congr rfl ?_
    intro e _
    exact KE_joinPoints_natAdd x y s e.1 e.2

private theorem isPairing_combinePair {m n : ℕ} {a : Fin m → TagC} {b : Fin n → TagC}
    {Pa : Finset (Fin m × Fin m)} {Pb : Finset (Fin n × Fin n)}
    (hPa : Pa ∈ Pairings (ZC a)) (hPb : Pb ∈ Pairings (ZC b)) :
    combinePair Pa Pb ∈ splitP a b := by
  classical
  unfold Pairings at hPa hPb
  rw [Finset.mem_filter] at hPa hPb
  obtain ⟨_, hPa⟩ := hPa
  obtain ⟨_, hPb⟩ := hPb
  unfold splitP
  rw [Finset.mem_filter]
  constructor
  · unfold Pairings
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold IsPairing
    constructor
    · intro e he
      rw [combinePair, Finset.mem_union] at he
      rcases he with he | he
      · rcases Finset.mem_image.mp he with ⟨eA, heA, rfl⟩
        have hA := hPa.1 eA heA
        refine ⟨?_, ?_, ?_⟩
        · show eA.1.val < eA.2.val
          exact hA.1
        · exact (mem_ZC_append_castAdd_iff (n := n) (a := a) (b := b) eA.1).mpr hA.2.1
        · exact (mem_ZC_append_castAdd_iff (n := n) (a := a) (b := b) eA.2).mpr hA.2.2
      · rcases Finset.mem_image.mp he with ⟨eB, heB, rfl⟩
        have hB := hPb.1 eB heB
        refine ⟨?_, ?_, ?_⟩
        · simpa [liftB] using Nat.add_lt_add_left hB.1 m
        · exact (mem_ZC_append_natAdd_iff (m := m) (a := a) (b := b) eB.1).mpr hB.2.1
        · exact (mem_ZC_append_natAdd_iff (m := m) (a := a) (b := b) eB.2).mpr hB.2.2
    · intro i hi
      rcases fin_eq_castAdd_or_natAdd (m := m) (n := n) i with ⟨iA, rfl⟩ | ⟨jB, rfl⟩
      · have hiA : iA ∈ ZC a :=
          (mem_ZC_append_castAdd_iff (n := n) (a := a) (b := b) iA).mp hi
        obtain ⟨eA, ⟨heAP, hieA⟩, huniqA⟩ := hPa.2 iA hiA
        refine ⟨liftA eA, ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨eA, heAP, rfl⟩)
        · rcases hieA with h | h
          · left; simp only [liftA]; rw [h]
          · right; simp only [liftA]; rw [h]
        · intro e' ⟨he', hie'⟩
          rw [combinePair, Finset.mem_union] at he'
          rcases he' with he'A | he'B
          · rcases Finset.mem_image.mp he'A with ⟨eA', heA'P, rfl⟩
            have hinc : eA'.1 = iA ∨ eA'.2 = iA := by
              rcases hie' with h | h
              · left
                have h1 : Fin.castAdd n eA'.1 = Fin.castAdd n iA := by
                  simpa [liftA] using h
                exact castAdd_inj h1
              · right
                have h1 : Fin.castAdd n eA'.2 = Fin.castAdd n iA := by
                  simpa [liftA] using h
                exact castAdd_inj h1
            have heq : eA' = eA := huniqA eA' ⟨heA'P, hinc⟩
            rw [heq]
          · rcases Finset.mem_image.mp he'B with ⟨eB', _, rfl⟩
            exact absurd hie' (liftB_incident_castAdd_false iA eB')
      · have hjB : jB ∈ ZC b :=
          (mem_ZC_append_natAdd_iff (m := m) (a := a) (b := b) jB).mp hi
        obtain ⟨eB, ⟨heBP, hieB⟩, huniqB⟩ := hPb.2 jB hjB
        refine ⟨liftB eB, ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨eB, heBP, rfl⟩)
        · rcases hieB with h | h
          · left; simp only [liftB]; rw [h]
          · right; simp only [liftB]; rw [h]
        · intro e' ⟨he', hie'⟩
          rw [combinePair, Finset.mem_union] at he'
          rcases he' with he'A | he'B
          · rcases Finset.mem_image.mp he'A with ⟨eA', _, rfl⟩
            exact absurd hie' (liftA_incident_natAdd_false jB eA')
          · rcases Finset.mem_image.mp he'B with ⟨eB', heB'P, rfl⟩
            have hinc : eB'.1 = jB ∨ eB'.2 = jB := by
              rcases hie' with h | h
              · left
                have h1 : Fin.natAdd m eB'.1 = Fin.natAdd m jB := by
                  simpa [liftB] using h
                exact natAdd_inj h1
              · right
                have h1 : Fin.natAdd m eB'.2 = Fin.natAdd m jB := by
                  simpa [liftB] using h
                exact natAdd_inj h1
            have heq : eB' = eB := huniqB eB' ⟨heB'P, hinc⟩
            rw [heq]
  · intro e he
    rw [combinePair, Finset.mem_union] at he
    rcases he with he | he
    · rcases Finset.mem_image.mp he with ⟨eA, _, rfl⟩
      exact splitPred_liftA eA
    · rcases Finset.mem_image.mp he with ⟨eB, _, rfl⟩
      exact splitPred_liftB eB

private theorem splitP_surj {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {a : Fin m → TagC} {b : Fin n → TagC}
    {P : Finset (Fin (m + n) × Fin (m + n))} (hP : P ∈ splitP a b) :
    ∃ Pa ∈ Pairings (ZC a), ∃ Pb ∈ Pairings (ZC b), combinePair Pa Pb = P := by
  classical
  unfold splitP at hP
  rw [Finset.mem_filter] at hP
  obtain ⟨hPpair, hPsplit⟩ := hP
  have hIs : IsPairing (ZC (Fin.append a b)) P := by
    unfold Pairings at hPpair
    rw [Finset.mem_filter] at hPpair
    exact hPpair.2
  have hlt2 : ∀ e ∈ P, e.1.val < m → e.2.val < m := by
    intro e he h1
    rcases hPsplit e he with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact h2
    · omega
  have hge2 : ∀ e ∈ P, m ≤ e.1.val → m ≤ e.2.val := by
    intro e he h1
    rcases hPsplit e he with ⟨h2, _⟩ | ⟨_, h2⟩
    · omega
    · exact h2
  set Pa : Finset (Fin m × Fin m) := (P.filter (fun e => e.1.val < m)).image (downEA hm) with hPa_def
  set Pb : Finset (Fin n × Fin n) := (P.filter (fun e => m ≤ e.1.val)).image (downEB hn) with hPb_def
  have himgA : Pa.image (liftA (m := m) (n := n)) = P.filter (fun e => e.1.val < m) := by
    rw [hPa_def]
    ext e
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨e0, he0, hfe⟩
      rcases Finset.mem_image.mp he0 with ⟨e1, he1, rfl⟩
      rw [Finset.mem_filter] at he1 ⊢
      obtain ⟨he1P, h1⟩ := he1
      have hfe' : liftA (n := n) (downEA hm e1) = e1 := liftA_downEA hm e1 h1 (hlt2 e1 he1P h1)
      have hee : e = e1 := by rw [← hfe, hfe']
      rw [hee]; exact ⟨he1P, h1⟩
    · intro he
      rw [Finset.mem_filter] at he
      obtain ⟨heP, h1⟩ := he
      refine Finset.mem_image.mpr ⟨downEA hm e, ?_, liftA_downEA hm e h1 (hlt2 e heP h1)⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heP, h1⟩, rfl⟩
  have himgB : Pb.image (liftB (m := m) (n := n)) = P.filter (fun e => m ≤ e.1.val) := by
    rw [hPb_def]
    ext e
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨e0, he0, hfe⟩
      rcases Finset.mem_image.mp he0 with ⟨e1, he1, rfl⟩
      rw [Finset.mem_filter] at he1 ⊢
      obtain ⟨he1P, h1⟩ := he1
      have hfe' : liftB (m := m) (downEB hn e1) = e1 := liftB_downEB hn e1 h1 (hge2 e1 he1P h1)
      have hee : e = e1 := by rw [← hfe, hfe']
      rw [hee]; exact ⟨he1P, h1⟩
    · intro he
      rw [Finset.mem_filter] at he
      obtain ⟨heP, h1⟩ := he
      refine Finset.mem_image.mpr ⟨downEB hn e, ?_, liftB_downEB hn e h1 (hge2 e heP h1)⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heP, h1⟩, rfl⟩
  have hcomb : combinePair Pa Pb = P := by
    unfold combinePair
    rw [himgA, himgB]
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hPe, _⟩ | ⟨hPe, _⟩) <;> exact hPe
    · intro hPe
      rcases lt_or_ge e.1.val m with h1 | h2
      · exact Or.inl ⟨hPe, h1⟩
      · exact Or.inr ⟨hPe, h2⟩
  have hPa_mem : Pa ∈ Pairings (ZC a) := by
    unfold Pairings
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold IsPairing
    constructor
    · intro e he
      rw [hPa_def] at he
      rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      rw [Finset.mem_filter] at he0
      obtain ⟨he0P, h1⟩ := he0
      have h2 := hlt2 e0 he0P h1
      have hlift := liftA_downEA hm e0 h1 h2
      have hz := hIs.1 e0 he0P
      refine ⟨?_, ?_, ?_⟩
      · have hval1 : ((downEA hm e0).1).val = e0.1.val :=
          congrArg (fun p : Fin (m + n) × Fin (m + n) => p.1.val) hlift
        have hval2 : ((downEA hm e0).2).val = e0.2.val :=
          congrArg (fun p : Fin (m + n) × Fin (m + n) => p.2.val) hlift
        exact Fin.lt_def.mpr (by rw [hval1, hval2]; exact Fin.lt_def.mp hz.1)
      · rw [← mem_ZC_append_castAdd_iff (n := n) (a := a) (b := b) (downEA hm e0).1]
        have h1eq : Fin.castAdd n (downEA hm e0).1 = e0.1 :=
          congrArg (fun p : Fin (m + n) × Fin (m + n) => p.1) hlift
        rw [h1eq]; exact hz.2.1
      · rw [← mem_ZC_append_castAdd_iff (n := n) (a := a) (b := b) (downEA hm e0).2]
        have h2eq : Fin.castAdd n (downEA hm e0).2 = e0.2 :=
          congrArg (fun p : Fin (m + n) × Fin (m + n) => p.2) hlift
        rw [h2eq]; exact hz.2.2
    · intro i hi
      have hi' : Fin.castAdd n i ∈ ZC (Fin.append a b) :=
        (mem_ZC_append_castAdd_iff (n := n) (a := a) (b := b) i).mpr hi
      obtain ⟨e0, ⟨he0P, hinc⟩, huniq⟩ := hIs.2 (Fin.castAdd n i) hi'
      have h1 : e0.1.val < m := by
        rcases hinc with h | h
        · rw [h]; exact i.isLt
        · have h2v : e0.2.val < m := by rw [h]; exact i.isLt
          rcases hPsplit e0 he0P with ⟨h1v, _⟩ | ⟨_, h2v'⟩
          · exact h1v
          · omega
      have h2 := hlt2 e0 he0P h1
      have hlift := liftA_downEA hm e0 h1 h2
      refine ⟨downEA hm e0, ⟨?_, ?_⟩, ?_⟩
      · rw [hPa_def]
        exact Finset.mem_image.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0P, h1⟩, rfl⟩
      · rcases hinc with h | h
        · left
          show downA (n := n) hm e0.1 = i
          rw [h]; exact downA_liftA hm i
        · right
          show downA (n := n) hm e0.2 = i
          rw [h]; exact downA_liftA hm i
      · intro e ⟨hePa, hince⟩
        rw [hPa_def] at hePa
        rcases Finset.mem_image.mp hePa with ⟨e1, he1, rfl⟩
        rw [Finset.mem_filter] at he1
        obtain ⟨he1P, he11⟩ := he1
        have hlift1 : liftA (n := n) (downEA hm e1) = e1 :=
          liftA_downEA hm e1 he11 (hlt2 e1 he1P he11)
        have hinc1 : (liftA (n := n) (downEA hm e1)).1 = Fin.castAdd n i ∨
            (liftA (n := n) (downEA hm e1)).2 = Fin.castAdd n i := by
          rcases hince with h | h
          · left; simp only [liftA]; rw [h]
          · right; simp only [liftA]; rw [h]
        have heq : liftA (n := n) (downEA hm e1) = e0 :=
          huniq (liftA (downEA hm e1)) ⟨by rw [hlift1]; exact he1P, hinc1⟩
        rw [← hlift1, heq]
  have hPb_mem : Pb ∈ Pairings (ZC b) := by
    unfold Pairings
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold IsPairing
    constructor
    · intro e he
      rw [hPb_def] at he
      rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      rw [Finset.mem_filter] at he0
      obtain ⟨he0P, h1⟩ := he0
      have h2 := hge2 e0 he0P h1
      have hlift := liftB_downEB hn e0 h1 h2
      have hz := hIs.1 e0 he0P
      refine ⟨?_, ?_, ?_⟩
      · have hval1 : m + ((downEB hn e0).1).val = e0.1.val :=
          congrArg (fun p : Fin (m + n) × Fin (m + n) => p.1.val) hlift
        have hval2 : m + ((downEB hn e0).2).val = e0.2.val :=
          congrArg (fun p : Fin (m + n) × Fin (m + n) => p.2.val) hlift
        exact Fin.lt_def.mpr (by omega)
      · rw [← mem_ZC_append_natAdd_iff (m := m) (a := a) (b := b) (downEB hn e0).1]
        have h1eq : Fin.natAdd m (downEB hn e0).1 = e0.1 :=
          congrArg (fun p : Fin (m + n) × Fin (m + n) => p.1) hlift
        rw [h1eq]; exact hz.2.1
      · rw [← mem_ZC_append_natAdd_iff (m := m) (a := a) (b := b) (downEB hn e0).2]
        have h2eq : Fin.natAdd m (downEB hn e0).2 = e0.2 :=
          congrArg (fun p : Fin (m + n) × Fin (m + n) => p.2) hlift
        rw [h2eq]; exact hz.2.2
    · intro j hj
      have hj' : Fin.natAdd m j ∈ ZC (Fin.append a b) :=
        (mem_ZC_append_natAdd_iff (m := m) (a := a) (b := b) j).mpr hj
      obtain ⟨e0, ⟨he0P, hinc⟩, huniq⟩ := hIs.2 (Fin.natAdd m j) hj'
      have h1 : m ≤ e0.1.val := by
        rcases hinc with h | h
        · rw [h]; simp only [Fin.val_natAdd]; omega
        · have h2v : m ≤ e0.2.val := by rw [h]; simp only [Fin.val_natAdd]; omega
          rcases hPsplit e0 he0P with ⟨h1v, h2v'⟩ | ⟨h1v, _⟩
          · omega
          · exact h1v
      have h2 := hge2 e0 he0P h1
      have hlift := liftB_downEB hn e0 h1 h2
      refine ⟨downEB hn e0, ⟨?_, ?_⟩, ?_⟩
      · rw [hPb_def]
        exact Finset.mem_image.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0P, h1⟩, rfl⟩
      · rcases hinc with h | h
        · left
          show downB (m := m) hn e0.1 = j
          rw [h]; exact downB_liftB hn j
        · right
          show downB (m := m) hn e0.2 = j
          rw [h]; exact downB_liftB hn j
      · intro e ⟨hePb, hince⟩
        rw [hPb_def] at hePb
        rcases Finset.mem_image.mp hePb with ⟨e1, he1, rfl⟩
        rw [Finset.mem_filter] at he1
        obtain ⟨he1P, he11⟩ := he1
        have hlift1 : liftB (m := m) (downEB hn e1) = e1 :=
          liftB_downEB hn e1 he11 (hge2 e1 he1P he11)
        have hinc1 : (liftB (m := m) (downEB hn e1)).1 = Fin.natAdd m j ∨
            (liftB (m := m) (downEB hn e1)).2 = Fin.natAdd m j := by
          rcases hince with h | h
          · left; simp only [liftB]; rw [h]
          · right; simp only [liftB]; rw [h]
        have heq : liftB (m := m) (downEB hn e1) = e0 :=
          huniq (liftB (downEB hn e1)) ⟨by rw [hlift1]; exact he1P, hinc1⟩
        rw [← hlift1, heq]
  exact ⟨Pa, hPa_mem, Pb, hPb_mem, hcomb⟩

private theorem sum_splitP {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → TagC) (b : Fin n → TagC) (x : Points m) (y : Points n) (s : Spacetime) :
    ∑ P ∈ splitP a b, ∏ e ∈ P, KE (joinPoints x (shiftPoints y s)) e.1 e.2 =
      (∑ Pa ∈ Pairings (ZC a), ∏ e ∈ Pa, KE x e.1 e.2) *
        (∑ Pb ∈ Pairings (ZC b), ∏ e ∈ Pb, KE (shiftPoints y s) e.1 e.2) := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun (p : Finset (Fin m × Fin m) × Finset (Fin n × Fin n)) _ => combinePair p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    exact isPairing_combinePair hp.1 hp.2
  · intro p1 hp1 p2 hp2 heq
    have h := combinePair_inj heq
    exact Prod.ext h.1 h.2
  · intro P hP
    rcases splitP_surj hm hn hP with ⟨Pa, hPa, Pb, hPb, hcomb⟩
    refine ⟨(Pa, Pb), ?_, hcomb⟩
    rw [Finset.mem_product]
    exact ⟨hPa, hPb⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    exact (prod_KE_combinePair x y s p.1 p.2).symm

private theorem truncatedPair_eq_crossP {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → TC.Tag) (b : Fin n → TC.Tag) (x : Points m) (y : Points n) (s : Spacetime) :
    truncatedPair TC a b x y s =
      (∏ k ∈ NZC (Fin.append a b), labelValC ((Fin.append a b) k)) *
        ∑ P ∈ crossP a b, ∏ e ∈ P, KE (joinPoints x (shiftPoints y s)) e.1 e.2 := by
  classical
  dsimp [truncatedPair, schwinger, TC, corrC]
  have hsum := sum_splitP hm hn a b x y s
  have hpart : (∑ P ∈ splitP a b, ∏ e ∈ P, KE (joinPoints x (shiftPoints y s)) e.1 e.2) +
      (∑ P ∈ crossP a b, ∏ e ∈ P, KE (joinPoints x (shiftPoints y s)) e.1 e.2) =
      ∑ P ∈ Pairings (ZC (Fin.append a b)),
        ∏ e ∈ P, KE (joinPoints x (shiftPoints y s)) e.1 e.2 := by
    simpa [splitP, crossP] using
      (Finset.sum_filter_add_sum_filter_not (Pairings (ZC (Fin.append a b)))
        (fun P : Finset (Fin (m + n) × Fin (m + n)) =>
          ∀ e ∈ P, splitPred (m := m) (n := n) e)
        (fun P => ∏ e ∈ P, KE (joinPoints x (shiftPoints y s)) e.1 e.2))
  rw [prod_NZC_append a b]
  rw [← hpart, hsum]
  ring

private theorem TC_clusteringAt_one : ClusteringAt TC 1 := by
  refine ⟨by norm_num, ?_⟩
  intro m n a b X Y hm hn hXc _hXsep hYc _hYsep
  classical
  obtain ⟨Rx, hRx⟩ := hXc.isBounded.subset_closedBall (0 : Points m)
  obtain ⟨Ry, hRy⟩ := hYc.isBounded.subset_closedBall (0 : Points n)
  set Mx : ℝ := max Rx 0 with hMxdef
  set My : ℝ := max Ry 0 with hMydef
  set M : ℝ := Mx + My with hMdef
  set C : ℂ := ∏ k ∈ NZC (Fin.append a b), labelValC ((Fin.append a b) k) with hCdef
  set N : ℕ := (Finset.univ : Finset (Fin (m + n) × Fin (m + n))).card with hNdef
  refine ⟨‖C‖ * ((crossP a b).card : ℝ) * ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ N) *
      Real.exp M, 0, ?_⟩
  intro x hx y hy s _hs
  have hxnorm : ‖x‖ ≤ Rx := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hRx hx
  have hynorm : ‖y‖ ≤ Ry := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hRy hy
  have hMx0 : Rx ≤ Mx := by rw [hMxdef]; exact le_max_left _ _
  have hMy0 : Ry ≤ My := by rw [hMydef]; exact le_max_left _ _
  have hxi : ∀ i : Fin m, ‖x i‖ ≤ Mx := fun i =>
    le_trans (PiLp.norm_apply_le x i) (le_trans hxnorm hMx0)
  have hyj : ∀ j : Fin n, ‖y j‖ ≤ My := fun j =>
    le_trans (PiLp.norm_apply_le y j) (le_trans hynorm hMy0)
  have hPbound : ∀ P ∈ crossP a b,
      ‖∏ e ∈ P, KE (joinPoints x (shiftPoints y s)) e.1 e.2‖ ≤
        Real.exp (M - ‖s‖) * (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ N := by
    intro P hP
    obtain ⟨hP1, hPnot⟩ := Finset.mem_filter.mp hP
    have hPpair : IsPairing (ZC (Fin.append a b)) P := (Finset.mem_filter.mp hP1).2
    push Not at hPnot
    obtain ⟨e₀, he₀, hns⟩ := hPnot
    unfold splitPred at hns
    have hltval : e₀.1.val < e₀.2.val := Fin.lt_def.mp (hPpair.1 e₀ he₀).1
    have h1lt : e₀.1.val < m := by
      by_contra hge
      have hge' : m ≤ e₀.1.val := Nat.le_of_not_lt hge
      have h2ge : m ≤ e₀.2.val := le_of_lt (lt_of_le_of_lt hge' hltval)
      exact hns (Or.inr ⟨hge', h2ge⟩)
    have h2ge : m ≤ e₀.2.val := by
      by_contra hlt2
      exact hns (Or.inl ⟨h1lt, Nat.lt_of_not_le hlt2⟩)
    let i : Fin m := ⟨e₀.1.val, h1lt⟩
    let j : Fin n := ⟨e₀.2.val - m, by omega⟩
    have he1 : e₀.1 = Fin.castAdd n i := Fin.ext (by simp [i])
    have he2 : e₀.2 = Fin.natAdd m j := by
      apply Fin.ext
      show e₀.2.val = m + (e₀.2.val - m)
      omega
    have hz1 : (joinPoints x (shiftPoints y s)) e₀.1 = x i := by
      rw [he1]; exact joinPoints_shift_castAdd x y s i
    have hz2 : (joinPoints x (shiftPoints y s)) e₀.2 = y j + s := by
      rw [he2]; exact joinPoints_shift_natAdd x y s j
    have hdist : ‖s‖ - M ≤ ‖x i - (y j + s)‖ := by
      have htri : ‖s‖ ≤ ‖x i - (y j + s)‖ + (‖x i‖ + ‖y j‖) := by
        have h1 : ‖s‖ = ‖((y j + s) - x i) + (x i - y j)‖ := by
          congr 1
          abel
        rw [h1]
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_sub_rev (y j + s) (x i)]
        linarith [norm_sub_le (x i) (y j)]
      have hM : ‖x i‖ + ‖y j‖ ≤ M := by
        have h := add_le_add (hxi i) (hyj j)
        rw [hMdef]
        exact h
      linarith
    have hKE : ‖KE (joinPoints x (shiftPoints y s)) e₀.1 e₀.2‖ ≤
        Real.exp (M - ‖s‖) * (3 / 2 : ℝ) := by
      unfold KE
      rw [hz1, hz2, norm_mul]
      have hnormExp : ‖((Real.exp (-Real.sqrt (1 + ‖x i - (y j + s)‖ ^ 2)) : ℝ) : ℂ)‖ =
          Real.exp (-Real.sqrt (1 + ‖x i - (y j + s)‖ ^ 2)) := by
        simp [Complex.norm_exp]
      rw [hnormExp]
      have hnormF : ‖1 + F (Complex.I * ((time (y j + s) - time (x i) : ℝ) : ℂ))
          (spatial (x i) 0 + spatial (y j + s) 0)‖ ≤ 3 / 2 :=
        (one_add_F_I_mul_bounds (time (y j + s) - time (x i))
          (spatial (x i) 0 + spatial (y j + s) 0)).2
      have hexpM : Real.exp (-Real.sqrt (1 + ‖x i - (y j + s)‖ ^ 2)) ≤
          Real.exp (M - ‖s‖) := by
        refine Real.exp_le_exp.mpr ?_
        have hsqrt : ‖x i - (y j + s)‖ ≤ Real.sqrt (1 + ‖x i - (y j + s)‖ ^ 2) := by
          have h1 : Real.sqrt (‖x i - (y j + s)‖ ^ 2) ≤
              Real.sqrt (1 + ‖x i - (y j + s)‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x i - (y j + s))])
          rwa [Real.sqrt_sq (norm_nonneg (x i - (y j + s)))] at h1
        linarith
      exact mul_le_mul hexpM hnormF (norm_nonneg _) (le_of_lt (Real.exp_pos _))
    have herase : ‖∏ e ∈ P.erase e₀, KE (joinPoints x (shiftPoints y s)) e.1 e.2‖ ≤
        (3 / 2 : ℝ) ^ N := by
      rw [norm_prod]
      refine le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun e _ => norm_KE_le _ e.1 e.2)) ?_
      rw [Finset.prod_const]
      have hcardNat : (P.erase e₀).card ≤ N := by
        rw [hNdef]
        exact Finset.card_le_card (Finset.subset_univ _)
      exact pow_le_pow_right₀ (by norm_num) hcardNat
    rw [← Finset.mul_prod_erase P
      (fun e => KE (joinPoints x (shiftPoints y s)) e.1 e.2) he₀, norm_mul]
    exact mul_le_mul hKE herase (norm_nonneg _)
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (by norm_num))
  have hsum : ‖∑ P ∈ crossP a b, ∏ e ∈ P, KE (joinPoints x (shiftPoints y s)) e.1 e.2‖ ≤
      ((crossP a b).card : ℝ) *
        (Real.exp (M - ‖s‖) * (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ N) := by
    refine le_trans (norm_sum_le (crossP a b)
      (fun P => ∏ e ∈ P, KE (joinPoints x (shiftPoints y s)) e.1 e.2)) ?_
    refine le_trans (Finset.sum_le_sum (fun P hP => hPbound P hP)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [truncatedPair_eq_crossP hm hn a b x y s, ← hCdef, norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg C)) ?_
  have hexpeq : Real.exp (M - ‖s‖) = Real.exp M * Real.exp (-(1 * ‖s‖)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine le_of_eq ?_
  rw [hexpeq]
  ring

/-! ## Milestone M5c-2: TC does not cluster at scales > 1 -/

private theorem TC_not_clusteringAt_of_gt_one {Δ : ℝ} (hΔ : 1 < Δ) : ¬ ClusteringAt TC Δ := by
  intro hClust
  let a0 : Fin 1 → TC.Tag := fun _ => ⟨0, (0 : ℂ)⟩
  let x0 : Points 1 := WithLp.toLp 2 (fun _ : Fin 1 => (0 : Spacetime))
  have hsep : ({x0} : Set (Points 1)) ⊆ WilsonFamily.separated 1 :=
    Set.singleton_subset_iff.mpr (fun i j _ => Subsingleton.elim i j)
  obtain ⟨K, R, hKR⟩ :=
    hClust.2 1 1 a0 a0 {x0} {x0} Nat.zero_lt_one Nat.zero_lt_one
      isCompact_singleton hsep isCompact_singleton hsep
  let t : ℝ := max (max R 1) ((Real.log (2 * Real.exp 2 * max K 1) + 1) / (Δ - 1))
  have ht1 : 1 ≤ t := le_trans (le_max_right R 1) (le_max_left _ _)
  have hΔt : 0 < Δ - 1 := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hRt : R ≤ t := le_trans (le_max_left R 1) (le_max_left _ _)
  have hloglt : Real.log (2 * Real.exp 2 * max K 1) < (Δ - 1) * t := by
    have h2 : (Real.log (2 * Real.exp 2 * max K 1) + 1) / (Δ - 1) ≤ t :=
      le_max_right _ _
    have h3 : Real.log (2 * Real.exp 2 * max K 1) + 1 ≤ (Δ - 1) * t := by
      have h4 : Real.log (2 * Real.exp 2 * max K 1) + 1 ≤ t * (Δ - 1) :=
        (div_le_iff₀ hΔt).mp h2
      calc Real.log (2 * Real.exp 2 * max K 1) + 1 ≤ t * (Δ - 1) := h4
        _ = (Δ - 1) * t := by ring
    linarith
  have htnorm : ‖timeVector t‖ = t := by
    rw [timeVector, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht0]
  have hlab0 : labelValC ((Fin.append a0 a0) (0 : Fin 2)) = 0 := rfl
  have hlab1 : labelValC ((Fin.append a0 a0) (1 : Fin 2)) = 0 := rfl
  have hlab : ∀ i : Fin 2, labelValC ((Fin.append a0 a0) i) = 0 := by
    intro i
    have hi : i.val = 0 ∨ i.val = 1 := by
      have := i.isLt
      omega
    rcases hi with h | h
    · have hie : i = (0 : Fin 2) := by
        apply Fin.ext
        show i.val = 0
        omega
      rw [hie]
      exact hlab0
    · have hie : i = (1 : Fin 2) := by
        apply Fin.ext
        show i.val = 1
        omega
      rw [hie]
      exact hlab1
  have hZCv : ZC (Fin.append a0 a0) = Finset.univ := by
    ext i
    simp only [ZC, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hlab i
  have hNZCv : NZC (Fin.append a0 a0) = ∅ := by
    ext i
    simp only [NZC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h => h (hlab i)
  have hIP : IsPairing (Finset.univ : Finset (Fin 2))
      {((0 : Fin 2), (1 : Fin 2))} := by
    constructor
    · intro e he
      rw [Finset.mem_singleton] at he
      subst he
      exact ⟨by decide, Finset.mem_univ _, Finset.mem_univ _⟩
    · intro i _
      fin_cases i
      · refine ⟨((0 : Fin 2), (1 : Fin 2)), ⟨by simp, Or.inl rfl⟩, ?_⟩
        intro e he
        simpa only [Finset.mem_singleton] using he.1
      · refine ⟨((0 : Fin 2), (1 : Fin 2)), ⟨by simp, Or.inr rfl⟩, ?_⟩
        intro e he
        simpa only [Finset.mem_singleton] using he.1
  have hPair2 : Pairings (Finset.univ : Finset (Fin 2)) =
      {({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2))} := by
    ext P
    simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hP
      obtain ⟨h1, h2⟩ := hP
      have hsub : ∀ e ∈ P, e = ((0 : Fin 2), (1 : Fin 2)) := by
        intro e he
        have hltv : e.1.val < e.2.val := (h1 e he).1
        have h1v : e.1.val < 2 := e.1.isLt
        have h2v : e.2.val < 2 := e.2.isLt
        apply Prod.ext
        · apply Fin.ext
          show e.1.val = 0
          omega
        · apply Fin.ext
          show e.2.val = 1
          omega
      have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ P := by
        obtain ⟨e, ⟨he, _⟩, -⟩ := h2 0 (Finset.mem_univ 0)
        have heq := hsub e he
        rw [← heq]
        exact he
      ext e
      simp only [Finset.mem_singleton]
      exact ⟨hsub e, fun h => h ▸ hmem⟩
    · intro hP
      rw [hP]
      exact hIP
  have hcross : crossP a0 a0 =
      {({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2))} := by
    unfold crossP
    rw [hZCv, hPair2]
    ext P
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩
      exact h
    · rintro h
      subst h
      refine ⟨rfl, ?_⟩
      intro hall
      exact absurd (hall ((0 : Fin 2), (1 : Fin 2)) (Finset.mem_singleton_self _))
        (by simp [splitPred])
  let z : Points 2 := joinPoints x0 (shiftPoints x0 (timeVector t))
  have htp : truncatedPair TC a0 a0 x0 x0 (timeVector t) = KE z 0 1 := by
    rw [truncatedPair_eq_crossP (m := 1) (n := 1) Nat.zero_lt_one Nat.zero_lt_one
      a0 a0 x0 x0 (timeVector t)]
    rw [hNZCv, hcross]
    simp only [Finset.prod_empty, one_mul, Finset.sum_singleton, Finset.prod_singleton]
    rfl
  have hcast0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := by ext; simp
  have hcast1 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := by ext; simp
  have hz0 : z 0 = (0 : Spacetime) := by
    have h := joinPoints_shift_castAdd x0 x0 (timeVector t) (0 : Fin 1)
    rw [hcast0] at h
    simpa [z] using h
  have hz1 : z 1 = timeVector t := by
    have h := joinPoints_shift_natAdd x0 x0 (timeVector t) (0 : Fin 1)
    rw [hcast1] at h
    simpa [z, x0] using h
  have hdist : ‖z 0 - z 1‖ = t := by
    rw [hz0, hz1, zero_sub, norm_neg, htnorm]
  have hKE : (1 / 2 : ℝ) * Real.exp (-(1 + t)) ≤ ‖KE z 0 1‖ := by
    unfold KE
    rw [norm_mul]
    have hnormExp : ‖((Real.exp (-Real.sqrt (1 + ‖z 0 - z 1‖ ^ 2)) : ℝ) : ℂ)‖ =
        Real.exp (-Real.sqrt (1 + ‖z 0 - z 1‖ ^ 2)) := by
      simp [Complex.norm_exp]
    rw [hnormExp, hdist]
    have hF : (1 / 2 : ℝ) ≤
        ‖1 + F (Complex.I * ((time (z 1) - time (z 0) : ℝ) : ℂ))
          (spatial (z 0) 0 + spatial (z 1) 0)‖ :=
      (one_add_F_I_mul_bounds (time (z 1) - time (z 0))
        (spatial (z 0) 0 + spatial (z 1) 0)).1
    have hsqrt : Real.sqrt (1 + t ^ 2) ≤ 1 + t := by
      have h1 : 1 + t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
      calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt ((1 + t) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 + t := by rw [Real.sqrt_sq (by linarith)]
    have hexp : Real.exp (-(1 + t)) ≤ Real.exp (-Real.sqrt (1 + t ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (1 / 2 : ℝ) * Real.exp (-(1 + t))
        ≤ (1 / 2 : ℝ) * Real.exp (-Real.sqrt (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ ‖1 + F (Complex.I * ((time (z 1) - time (z 0) : ℝ) : ℂ))
            (spatial (z 0) 0 + spatial (z 1) 0)‖ * Real.exp (-Real.sqrt (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_right hF (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-Real.sqrt (1 + t ^ 2)) *
            ‖1 + F (Complex.I * ((time (z 1) - time (z 0) : ℝ) : ℂ))
              (spatial (z 0) 0 + spatial (z 1) 0)‖ := mul_comm _ _
  have hmid : (1 / (2 * Real.exp 2)) * Real.exp (-t) ≤
      (1 / 2 : ℝ) * Real.exp (-(1 + t)) := by
    have hexp2 : (1 / (2 * Real.exp 2)) = (1 / 2 : ℝ) * Real.exp (-2) := by
      rw [Real.exp_neg]
      have hne : Real.exp 2 ≠ 0 := ne_of_gt (Real.exp_pos 2)
      field_simp
    rw [hexp2, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hKle : K * Real.exp (-(Δ * t)) < (1 / (2 * Real.exp 2)) * Real.exp (-t) := by
    have hmaxpos : 0 < max K 1 := by
      have h := le_max_right K 1
      linarith
    have hApos : 0 < 2 * Real.exp 2 * max K 1 :=
      mul_pos (mul_pos (by norm_num) (Real.exp_pos 2)) hmaxpos
    have hxlt : Real.exp (-((Δ - 1) * t)) < (2 * Real.exp 2 * max K 1)⁻¹ := by
      have h1 : Real.exp (-((Δ - 1) * t)) < Real.exp (-Real.log (2 * Real.exp 2 * max K 1)) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h2 : Real.exp (-Real.log (2 * Real.exp 2 * max K 1)) =
          (2 * Real.exp 2 * max K 1)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hApos]
      rwa [h2] at h1
    have hsplit : Real.exp (-(Δ * t)) =
        Real.exp (-((Δ - 1) * t)) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hKA : max K 1 * (2 * Real.exp 2 * max K 1)⁻¹ = 1 / (2 * Real.exp 2) := by
      have hmulA : (2 * Real.exp 2) * (max K 1 * (2 * Real.exp 2 * max K 1)⁻¹) = 1 := by
        calc (2 * Real.exp 2) * (max K 1 * (2 * Real.exp 2 * max K 1)⁻¹)
            = (2 * Real.exp 2 * max K 1) * (2 * Real.exp 2 * max K 1)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hApos)
      have h2ne : 2 * Real.exp 2 ≠ 0 :=
        ne_of_gt (mul_pos (by norm_num) (Real.exp_pos 2))
      calc max K 1 * (2 * Real.exp 2 * max K 1)⁻¹
          = (2 * Real.exp 2)⁻¹ * ((2 * Real.exp 2) * (max K 1 * (2 * Real.exp 2 * max K 1)⁻¹)) := by
            rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
        _ = (2 * Real.exp 2)⁻¹ * 1 := by rw [hmulA]
        _ = 1 / (2 * Real.exp 2) := by rw [one_div, mul_one]
    have he : 0 < Real.exp (-t) := Real.exp_pos _
    have hx0 : 0 ≤ Real.exp (-((Δ - 1) * t)) := le_of_lt (Real.exp_pos _)
    have hinner : K * Real.exp (-((Δ - 1) * t)) < 1 / (2 * Real.exp 2) := by
      have h1 : K * Real.exp (-((Δ - 1) * t)) ≤ max K 1 * Real.exp (-((Δ - 1) * t)) :=
        mul_le_mul_of_nonneg_right (le_max_left K 1) hx0
      have h2 : max K 1 * Real.exp (-((Δ - 1) * t)) <
          max K 1 * (2 * Real.exp 2 * max K 1)⁻¹ :=
        mul_lt_mul_of_pos_left hxlt hmaxpos
      rw [hKA] at h2
      linarith
    rw [hsplit]
    calc K * (Real.exp (-((Δ - 1) * t)) * Real.exp (-t))
        = (K * Real.exp (-((Δ - 1) * t))) * Real.exp (-t) := by ring
      _ < (1 / (2 * Real.exp 2)) * Real.exp (-t) := mul_lt_mul_of_pos_right hinner he
  have hup : ‖truncatedPair TC a0 a0 x0 x0 (timeVector t)‖ ≤ K * Real.exp (-(Δ * t)) := by
    have h := hKR x0 (Set.mem_singleton x0) x0 (Set.mem_singleton x0) (timeVector t)
      (by simpa [htnorm] using hRt)
    simpa [htnorm] using h
  have hlo : (1 / (2 * Real.exp 2)) * Real.exp (-t) ≤
      ‖truncatedPair TC a0 a0 x0 x0 (timeVector t)‖ := by
    rw [htp]
    exact le_trans hmid hKE
  linarith [hlo, hup, hKle]

private theorem TC_hasClusteringGap : HasClusteringGap TC :=
  ⟨⟨1, TC_clusteringAt_one⟩,
    ⟨1, fun _ h => by_contra fun hlt => TC_not_clusteringAt_of_gt_one (lt_of_not_ge hlt) h⟩⟩

private theorem vector_theoryC (L : List (ℂ × YangMills.TestFunction)) :
    (theoryC.fields.vector L).1 =
      (L.map (fun p => p.1 * ∫ u : Spacetime, p.2 u)).prod := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    rfl

private theorem vacuumExpectation_TC {n : ℕ} (v : Fin n → TagC)
    (tests : Fin n → YangMills.TestFunction) :
    TC.theory.fields.vacuumExpectation (fun i => TC.toLabel (v i).1 (v i).2) tests =
      ∏ i : Fin n, (labelValC (v i) * ∫ u : Spacetime, tests i u) := by
  have hvec : (theoryC.fields.vector (List.ofFn fun i =>
      (labelValC (v i), tests i))).1 =
      ((List.ofFn fun i => (labelValC (v i), tests i)).map
        (fun p : ℂ × YangMills.TestFunction => p.1 * ∫ u : Spacetime, p.2 u)).prod :=
    vector_theoryC (List.ofFn fun i => (labelValC (v i), tests i))
  have hprod : ((List.ofFn fun i => (labelValC (v i), tests i)).map
        (fun p : ℂ × YangMills.TestFunction => p.1 * ∫ u : Spacetime, p.2 u)).prod =
      ∏ i : Fin n, (labelValC (v i) * ∫ u : Spacetime, tests i u) := by
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  unfold FieldSystem.vacuumExpectation
  change inner ℂ (1 : ℂ) (theoryC.fields.vector (List.ofFn fun i =>
    (labelValC (v i), tests i))).1 = _
  rw [hvec, hprod, RCLike.inner_apply, map_one, mul_one]

private theorem vacuumExpectation_TC_eq_zero_of_nonempty {n : ℕ} {v : Fin n → TagC}
    (hne : (ZC v).Nonempty) (tests : Fin n → YangMills.TestFunction) :
    TC.theory.fields.vacuumExpectation (fun i => TC.toLabel (v i).1 (v i).2) tests = 0 := by
  rw [vacuumExpectation_TC]
  obtain ⟨i, hi⟩ := hne
  classical
  unfold ZC at hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [(Finset.mem_filter.mp hi).2, zero_mul])

private def pointsZeroEquiv : Points 0 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) where
  toFun _ := 0
  invFun _ := 0
  left_inv x := Subsingleton.elim _ _
  right_inv y := Subsingleton.elim _ _
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  norm_map' x := by simp [Subsingleton.elim x 0]

private def pointsSuccEquiv (n : ℕ) :
    Points (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Spacetime × Points n) where
  toFun x := WithLp.toLp 2 (x.ofLp 0, WithLp.toLp 2 (fun i : Fin n => x.ofLp i.succ))
  invFun p := WithLp.toLp 2 (Fin.cons p.ofLp.1 p.ofLp.2.ofLp)
  left_inv x := by
    apply PiLp.ext
    intro i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext <;> rfl
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2
    ext <;> rfl
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2
    ext <;> rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x.ofLp 0‖ ^ 2
        + ‖(WithLp.toLp 2 (fun i : Fin n => x.ofLp i.succ) : Points n)‖ ^ 2 = ‖x‖ ^ 2
    have h1 : ‖(WithLp.toLp 2 (fun i : Fin n => x.ofLp i.succ) : Points n)‖ ^ 2
        = ∑ i : Fin n, ‖x.ofLp i.succ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    have h2 : ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ∑ i : Fin n, ‖x.ofLp i.succ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    rw [h1, ← h2]

private theorem integral_points_prod :
    ∀ (n : ℕ) (f : Fin n → Spacetime → ℂ),
      ∫ x : Points n, (∏ i : Fin n, f i (x.ofLp i)) = ∏ i : Fin n, ∫ u : Spacetime, f i u
  | 0, _ => by
    have hmp : MeasurePreserving pointsZeroEquiv.toHomeomorph.toMeasurableEquiv :=
      pointsZeroEquiv.measurePreserving
    have h1 : (∫ _ : Points 0, (1 : ℂ)) =
        ∫ _ : EuclideanSpace ℝ (Fin 0), (1 : ℂ) :=
      hmp.integral_comp' (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℂ))
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [h1, volume_euclideanSpace_eq_dirac, integral_dirac]
  | n + 1, f => by
    let e := pointsSuccEquiv n
    let eMeas : Points (n + 1) ≃ᵐ Spacetime × Points n :=
      e.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Spacetime × Points n)).symm
    have hmp : MeasurePreserving eMeas :=
      (WithLp.volume_preserving_ofLp Spacetime (Points n)).comp e.measurePreserving
    have hprod : ∀ x : Points (n + 1),
        (∏ i : Fin (n + 1), f i (x.ofLp i)) =
          f 0 (eMeas x).1 * ∏ i : Fin n, f i.succ ((eMeas x).2.ofLp i) := by
      intro x
      exact Fin.prod_univ_succ (fun i : Fin (n + 1) => f i (x.ofLp i))
    simp_rw [hprod]
    rw [hmp.integral_comp' (fun p : Spacetime × Points n => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2.ofLp i)),
      Measure.volume_eq_prod Spacetime (Points n),
      MeasureTheory.integral_prod_mul (f 0) (fun y : Points n => ∏ i : Fin n, f i.succ (y.ofLp i)),
      integral_points_prod n (fun i => f i.succ)]
    exact (Fin.prod_univ_succ (fun i : Fin (n + 1) => ∫ u : Spacetime, f i u)).symm

private theorem TC_boundary_case_empty {n : ℕ} (v : Fin n → TC.Tag) (hZ : ZC v = ∅)
    (height : Fin n → ℝ) (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, TC.continuation v (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x)
      (𝓝[>] 0) (𝓝 (TC.theory.fields.vacuumExpectation (fun i => TC.toLabel (v i).1 (v i).2) tests)) := by
  have hNZ : NZC v = Finset.univ := by
    ext i
    simp only [NZC, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro h0
    have hi : i ∈ ZC v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
    rw [hZ] at hi
    exact Finset.notMem_empty i hi
  have hcont : ∀ r x,
      TC.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) =
        ∏ i : Fin n, labelValC (v i) := by
    intro r x
    change contC v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) = _
    unfold contC
    rw [hNZ, hZ, Pairings_empty, Finset.sum_singleton, Finset.prod_empty, mul_one]
  simp_rw [hcont, Hierarchy.tensorTest]
  have hint :
      (∫ x : Points n, (∏ i : Fin n, labelValC (v i)) * ∏ i : Fin n, tests i (x.ofLp i)) =
        TC.theory.fields.vacuumExpectation (fun i => TC.toLabel (v i).1 (v i).2) tests := by
    rw [integral_const_mul, integral_points_prod n (fun i u => tests i u),
      ← Finset.prod_mul_distrib, vacuumExpectation_TC]
  simp_rw [hint]
  exact tendsto_const_nhds

private theorem TC_boundary_case_odd {n : ℕ} (v : Fin n → TC.Tag) (hodd : (ZC v).card % 2 = 1)
    (height : Fin n → ℝ) (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, TC.continuation v (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x)
      (𝓝[>] 0) (𝓝 (TC.theory.fields.vacuumExpectation (fun i => TC.toLabel (v i).1 (v i).2) tests)) := by
  have hP : Pairings (ZC v) = ∅ := Pairings_odd_eq_empty hodd
  have hcont : ∀ r x,
      TC.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) = 0 := by
    intro r x
    change contC v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) = 0
    unfold contC
    rw [hP, Finset.sum_empty, mul_zero]
  have hne : (ZC v).Nonempty := Finset.card_pos.mp (by omega)
  simp_rw [hcont, zero_mul, integral_zero, vacuumExpectation_TC_eq_zero_of_nonempty hne tests]
  exact tendsto_const_nhds

private def coordBox {n : ℕ} (lo hi : Fin n → Axis → ℝ) : Set (Points n) :=
  {x | ∀ i a, x.ofLp i a ∈ Set.Ioo (lo i a) (hi i a)}

private theorem measurableSet_spacetime_box (lo hi : Axis → ℝ) :
    MeasurableSet {u : Spacetime | ∀ a : Axis, u.ofLp a ∈ Set.Ioo (lo a) (hi a)} := by
  have hset : {u : Spacetime | ∀ a : Axis, u.ofLp a ∈ Set.Ioo (lo a) (hi a)} =
      (@WithLp.ofLp 2 (Axis → ℝ)) ⁻¹'
        (Set.pi Set.univ fun a : Axis => Set.Ioo (lo a) (hi a)) := by
    ext u
    simp [Set.mem_pi]
  rw [hset]
  exact (MeasurableSet.univ_pi fun a => measurableSet_Ioo).preimage
    (PiLp.volume_preserving_ofLp Axis).measurable

private theorem volume_spacetime_box (lo hi : Axis → ℝ) :
    volume {u : Spacetime | ∀ a : Axis, u.ofLp a ∈ Set.Ioo (lo a) (hi a)} =
      ∏ a : Axis, ENNReal.ofReal (hi a - lo a) := by
  have hset : {u : Spacetime | ∀ a : Axis, u.ofLp a ∈ Set.Ioo (lo a) (hi a)} =
      (@WithLp.ofLp 2 (Axis → ℝ)) ⁻¹'
        (Set.pi Set.univ fun a : Axis => Set.Ioo (lo a) (hi a)) := by
    ext u
    simp [Set.mem_pi]
  have hS : MeasurableSet (Set.pi Set.univ fun a : Axis => Set.Ioo (lo a) (hi a)) :=
    MeasurableSet.univ_pi fun a => measurableSet_Ioo
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Axis → ℝ)) :=
    PiLp.volume_preserving_ofLp Axis
  have h1 : volume ((@WithLp.ofLp 2 (Axis → ℝ)) ⁻¹'
        (Set.pi Set.univ fun a : Axis => Set.Ioo (lo a) (hi a))) =
      volume (Set.pi Set.univ fun a : Axis => Set.Ioo (lo a) (hi a)) := by
    rw [← Measure.map_apply hmp.measurable hS, hmp.map_eq]
  rw [hset, h1]
  exact Real.volume_pi_Ioo

private theorem measurableSet_coordBox {n : ℕ} (lo hi : Fin n → Axis → ℝ) :
    MeasurableSet (coordBox lo hi) := by
  induction n with
  | zero =>
    have hset : coordBox lo hi = (Set.univ : Set (Points 0)) := by
      ext x
      simp only [coordBox, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro i
      exact Fin.elim0 i
    rw [hset]
    exact MeasurableSet.univ
  | succ n ih =>
    let e := pointsSuccEquiv n
    let eMeas : Points (n + 1) ≃ᵐ Spacetime × Points n :=
      e.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Spacetime × Points n)).symm
    have hmp : MeasurePreserving eMeas :=
      (WithLp.volume_preserving_ofLp Spacetime (Points n)).comp e.measurePreserving
    have hx1 : ∀ (x : Points (n + 1)) (a : Axis), (eMeas x).1.ofLp a = x.ofLp 0 a :=
      fun _ _ => rfl
    have hx2 : ∀ (x : Points (n + 1)) (i : Fin n) (a : Axis),
        ((eMeas x).2.ofLp i) a = x.ofLp i.succ a := fun _ _ _ => rfl
    have hset : coordBox lo hi = eMeas ⁻¹'
        ({u : Spacetime | ∀ a : Axis, u.ofLp a ∈ Set.Ioo (lo 0 a) (hi 0 a)} ×ˢ
          coordBox (fun i : Fin n => lo i.succ) (fun i : Fin n => hi i.succ)) := by
      ext x
      simp only [coordBox, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, hx1, hx2,
        Fin.forall_fin_succ, iff_self]
    rw [hset]
    exact MeasurableSet.preimage
      ((measurableSet_spacetime_box (lo 0) (hi 0)).prod
        (ih (fun i : Fin n => lo i.succ) (fun i : Fin n => hi i.succ)))
      hmp.measurable

private theorem volume_coordBox {n : ℕ} (lo hi : Fin n → Axis → ℝ) :
    volume (coordBox lo hi) = ∏ i : Fin n, ∏ a : Axis, ENNReal.ofReal (hi i a - lo i a) := by
  induction n with
  | zero =>
    have hset : coordBox lo hi = (Set.univ : Set (Points 0)) := by
      ext x
      simp only [coordBox, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro i
      exact Fin.elim0 i
    have hmp : MeasurePreserving pointsZeroEquiv.toHomeomorph.toMeasurableEquiv :=
      pointsZeroEquiv.measurePreserving
    have h1 : Measure.map pointsZeroEquiv.toHomeomorph.toMeasurableEquiv volume
        (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = volume (Set.univ : Set (Points 0)) := by
      rw [Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [hset, ← h1, hmp.map_eq, volume_euclideanSpace_eq_dirac]
    simp
  | succ n ih =>
    let e := pointsSuccEquiv n
    let eMeas : Points (n + 1) ≃ᵐ Spacetime × Points n :=
      e.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Spacetime × Points n)).symm
    have hmp : MeasurePreserving eMeas :=
      (WithLp.volume_preserving_ofLp Spacetime (Points n)).comp e.measurePreserving
    have hx1 : ∀ (x : Points (n + 1)) (a : Axis), (eMeas x).1.ofLp a = x.ofLp 0 a :=
      fun _ _ => rfl
    have hx2 : ∀ (x : Points (n + 1)) (i : Fin n) (a : Axis),
        ((eMeas x).2.ofLp i) a = x.ofLp i.succ a := fun _ _ _ => rfl
    have hset : coordBox lo hi = eMeas ⁻¹'
        ({u : Spacetime | ∀ a : Axis, u.ofLp a ∈ Set.Ioo (lo 0 a) (hi 0 a)} ×ˢ
          coordBox (fun i : Fin n => lo i.succ) (fun i : Fin n => hi i.succ)) := by
      ext x
      simp only [coordBox, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, hx1, hx2,
        Fin.forall_fin_succ, iff_self]
    have hS0 : MeasurableSet {u : Spacetime | ∀ a : Axis, u.ofLp a ∈ Set.Ioo (lo 0 a) (hi 0 a)} :=
      measurableSet_spacetime_box (lo 0) (hi 0)
    have hS1 : MeasurableSet (coordBox (fun i : Fin n => lo i.succ) (fun i : Fin n => hi i.succ)) :=
      measurableSet_coordBox (fun i : Fin n => lo i.succ) (fun i : Fin n => hi i.succ)
    have hvol : volume (coordBox lo hi) = volume
        ({u : Spacetime | ∀ a : Axis, u.ofLp a ∈ Set.Ioo (lo 0 a) (hi 0 a)} ×ˢ
          coordBox (fun i : Fin n => lo i.succ) (fun i : Fin n => hi i.succ)) := by
      rw [hset, ← Measure.map_apply hmp.measurable (hS0.prod hS1), hmp.map_eq]
    rw [hvol, Measure.volume_eq_prod Spacetime (Points n), Measure.prod_prod,
      volume_spacetime_box (lo 0) (hi 0),
      ih (fun i : Fin n => lo i.succ) (fun i : Fin n => hi i.succ)]
    exact (Fin.prod_univ_succ
      (fun i : Fin (n + 1) => ∏ a : Axis, ENNReal.ofReal (hi i a - lo i a))).symm

private theorem exists_pairing_of_even_card {n : ℕ} (S : Finset (Fin n)) (heven : S.card % 2 = 0) :
    ∃ P, P ∈ Pairings S := by
  have hmain : ∀ k, ∀ (S : Finset (Fin n)), S.card = k → S.card % 2 = 0 →
      ∃ P, P ∈ Pairings S := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k' ih S hk heven
    rcases S.eq_empty_or_nonempty with hSe | hne
    · rw [hSe]
      exact ⟨∅, by rw [Pairings_empty]; simp⟩
    have h2 : 2 ≤ S.card := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hne
      omega
    obtain ⟨a, ha_mem⟩ := hne
    have hTne : (S.erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha_mem]
      omega
    obtain ⟨b, hb_mem'⟩ := hTne
    have hb_mem : b ∈ S := Finset.mem_of_mem_erase hb_mem'
    have hba : b ≠ a := Finset.ne_of_mem_erase hb_mem'
    obtain ⟨p, q, hpq, hp_mem, hq_mem', hq_mem⟩ :
        ∃ p q : Fin n, p < q ∧ p ∈ S ∧ q ∈ S.erase p ∧ q ∈ S := by
      rcases lt_or_gt_of_ne hba with hlt | hlt
      · exact ⟨b, a, hlt, hb_mem, Finset.mem_erase.mpr ⟨hba.symm, ha_mem⟩, ha_mem⟩
      · exact ⟨a, b, hlt, ha_mem, Finset.mem_erase.mpr ⟨hba, hb_mem⟩, hb_mem⟩
    set S' := (S.erase p).erase q with hS'_def
    have hS'_sub : S' ⊆ S := by
      intro x hx
      rw [hS'_def] at hx
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hcard' : S'.card = S.card - 2 := by
      rw [hS'_def, Finset.card_erase_of_mem hq_mem', Finset.card_erase_of_mem hp_mem]
      omega
    have hcard'lt : S'.card < k' := by omega
    have heven' : S'.card % 2 = 0 := by omega
    obtain ⟨P', hP'⟩ := ih S'.card hcard'lt S' rfl heven'
    have hP'pair : IsPairing S' P' := by
      simpa only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] using hP'
    have hp_not : p ∉ S' := by
      rw [hS'_def]
      exact fun h : p ∈ (S.erase p).erase q => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hq_not : q ∉ S' := by
      rw [hS'_def]
      exact Finset.notMem_erase q (S.erase p)
    refine ⟨insert (p, q) P', ?_⟩
    simp only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold IsPairing
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with h | heP'
      · rw [h]
        exact ⟨hpq, hp_mem, hq_mem⟩
      · obtain ⟨hlt, h1, h2⟩ := hP'pair.1 e heP'
        exact ⟨hlt, hS'_sub h1, hS'_sub h2⟩
    · intro i hi
      by_cases hip : i = p
      · rw [hip]
        refine ⟨(p, q), ⟨Finset.mem_insert_self (p, q) P', Or.inl rfl⟩, ?_⟩
        rintro y ⟨hymem, hy⟩
        rcases Finset.mem_insert.mp hymem with h | h
        · exact h
        · obtain ⟨-, h1, h2⟩ := hP'pair.1 y h
          rcases hy with h3 | h3
          · exact absurd (h3 ▸ h1) hp_not
          · exact absurd (h3 ▸ h2) hp_not
      · by_cases hiq : i = q
        · rw [hiq]
          refine ⟨(p, q), ⟨Finset.mem_insert_self (p, q) P', Or.inr rfl⟩, ?_⟩
          rintro y ⟨hymem, hy⟩
          rcases Finset.mem_insert.mp hymem with h | h
          · exact h
          · obtain ⟨-, h1, h2⟩ := hP'pair.1 y h
            rcases hy with h3 | h3
            · exact absurd (h3 ▸ h1) hq_not
            · exact absurd (h3 ▸ h2) hq_not
        · have hiS' : i ∈ S' := by
            rw [hS'_def]
            exact Finset.mem_erase.mpr ⟨hiq, Finset.mem_erase.mpr ⟨hip, hi⟩⟩
          obtain ⟨e0, ⟨he0mem, he0prop⟩, he0uniq⟩ := hP'pair.2 i hiS'
          refine ⟨e0, ⟨Finset.mem_insert_of_mem he0mem, he0prop⟩, ?_⟩
          rintro y ⟨hymem, hy⟩
          rcases Finset.mem_insert.mp hymem with h | hyP'
          · rw [h] at hy
            rcases hy with h3 | h3
            · exact absurd h3.symm hip
            · exact absurd h3.symm hiq
          · exact he0uniq y ⟨hyP', hy⟩
  exact hmain S.card S rfl heven

private theorem pairing_diff_nonempty {n : ℕ} {S : Finset (Fin n)} {P Pstar : Finset (Fin n × Fin n)}
    (hP : P ∈ Pairings S) (hPstar : Pstar ∈ Pairings S) (hne : P ≠ Pstar) :
    (Pstar \ P).Nonempty := by
  by_contra h
  have hsub : Pstar ⊆ P := by
    intro e he
    by_contra hnot
    exact h ⟨e, Finset.mem_sdiff.mpr ⟨he, hnot⟩⟩
  have hPpair : IsPairing S P := by
    simpa only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] using hP
  have hPstarpair : IsPairing S Pstar := by
    simpa only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] using hPstar
  refine hne (Finset.Subset.antisymm hsub ?_).symm
  intro e he
  obtain ⟨-, h1S, -⟩ := hPpair.1 e he
  obtain ⟨e0, ⟨-, he0⟩, huniq⟩ := hPpair.2 e.1 h1S
  obtain ⟨e', ⟨he'Pstar, he'⟩, -⟩ := hPstarpair.2 e.1 h1S
  have he'P : e' ∈ P := hsub he'Pstar
  have h1 : e = e0 := huniq e ⟨he, Or.inl rfl⟩
  have h2 : e' = e0 := huniq e' ⟨he'P, he'⟩
  rw [h1, ← h2]
  exact he'Pstar

private theorem not_integrable_of_box_blowup {n : ℕ} {g : Points n → ℂ}
    (h : ∀ M : ℝ, ∃ U : Set (Points n), MeasurableSet U ∧ ∃ c : ℝ, 0 ≤ c ∧
      (∀ x ∈ U, c ≤ ‖g x‖) ∧ ENNReal.ofReal M ≤ ENNReal.ofReal c * volume U) :
    ¬ Integrable g := by
  intro hg
  set L := ∫⁻ x, ‖g x‖ₑ
  have hLtop : L ≠ ⊤ := hg.2.ne
  obtain ⟨U, hU, c, hc0, hcb, hM⟩ := h (L.toReal + 1)
  have h1 : ∫⁻ _ in U, ENNReal.ofReal c = ENNReal.ofReal c * volume U := by
    rw [lintegral_const]
    simp [Measure.restrict_apply]
  have h2 : ∫⁻ _ in U, ENNReal.ofReal c ≤ ∫⁻ x in U, ‖g x‖ₑ := by
    refine setLIntegral_mono' hU fun x hx => ?_
    calc ENNReal.ofReal c ≤ ENNReal.ofReal ‖g x‖ := ENNReal.ofReal_le_ofReal (hcb x hx)
      _ = ‖g x‖ₑ := by simp
  have h3 : ∫⁻ x in U, ‖g x‖ₑ ≤ L := by
    have h4 : ∫⁻ x in U, ‖g x‖ₑ ≤ ∫⁻ x in Set.univ, ‖g x‖ₑ :=
      lintegral_mono_set (Set.subset_univ U)
    simpa using h4
  have h5 : ENNReal.ofReal (L.toReal + 1) ≤ L :=
    le_trans hM (le_trans (le_of_eq h1.symm) (le_trans h2 h3))
  have h6 : L.toReal + 1 ≤ L.toReal := by
    calc L.toReal + 1 = (ENNReal.ofReal (L.toReal + 1)).toReal := by
          rw [ENNReal.toReal_ofReal (by positivity)]
      _ ≤ L.toReal := ENNReal.toReal_mono hLtop h5
  linarith

/-! ## Increment M6b-2: prefactor bounds, prefix bounds, generic avoidance -/

private theorem sqrt_bound_of_sq_le_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at h'

private theorem norm_cpow_half_le {z : ℂ} {Mz : ℝ} (hMz : 0 ≤ Mz) (hz : ‖z‖ ≤ Mz) :
    ‖z ^ ((1 / 2 : ℂ))‖ ≤ 1 + Mz := by
  rw [Complex.cpow_def]
  by_cases h0 : z = 0
  · rw [if_pos h0]
    have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
    rw [if_neg hne, norm_zero]
    linarith
  · rw [if_neg h0, Complex.norm_exp]
    have hmul : (Complex.log z * (1 / 2 : ℂ)).re = (1 / 2 : ℝ) * Real.log ‖z‖ := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, mul_comm, Complex.re_ofReal_mul, Complex.log_re]
    rw [hmul]
    by_cases h1 : ‖z‖ ≤ 1
    · have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg z) h1
      have h2 : (1 / 2 : ℝ) * Real.log ‖z‖ ≤ 0 := by nlinarith
      calc Real.exp ((1 / 2 : ℝ) * Real.log ‖z‖) ≤ Real.exp 0 := Real.exp_le_exp.mpr h2
        _ = 1 := Real.exp_zero
        _ ≤ 1 + Mz := by linarith
    · push_neg at h1
      have hpos : 0 < Real.log ‖z‖ := Real.log_pos h1
      have hl : Real.log ‖z‖ ≤ Real.log (1 + Mz) := Real.log_le_log (by linarith) (by linarith)
      have h2 : (1 / 2 : ℝ) * Real.log ‖z‖ ≤ Real.log (1 + Mz) := by nlinarith
      calc Real.exp ((1 / 2 : ℝ) * Real.log ‖z‖) ≤ Real.exp (Real.log (1 + Mz)) :=
            Real.exp_le_exp.mpr h2
        _ = 1 + Mz := Real.exp_log (by linarith)

private theorem prefactor_Kt_arg_bound {n : ℕ} (height : Fin n → ℝ) (r : ℝ) (xStar : Points n)
    {R_box : ℝ} (hR : 0 ≤ R_box) :
    ∃ M_arg : ℝ, 0 ≤ M_arg ∧ ∀ x : Points n,
      (∀ i a, |x.ofLp i a - xStar.ofLp i a| ≤ R_box) → ∀ i j : Fin n,
      ‖(1 + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ)
          - (Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i) ^ 2)
          ^ ((1 / 2 : ℂ))‖ ≤ M_arg := by
  have hS0 : 0 ≤ ∑ i' : Fin n, ∑ a' : Axis, |xStar.ofLp i' a'| :=
    Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun a' _ => abs_nonneg _
  set C : ℝ := (∑ i' : Fin n, ∑ a' : Axis, |xStar.ofLp i' a'|) + R_box with hC
  have hC0 : 0 ≤ C := by rw [hC]; linarith
  set Ht : ℝ := ∑ i' : Fin n, |r * height i'| with hHt
  have hHt0 : 0 ≤ Ht := Finset.sum_nonneg fun i' _ => abs_nonneg _
  set Ab : ℝ := 2 * C + 2 * Ht with hAb
  have hAb0 : 0 ≤ Ab := by rw [hAb]; linarith
  refine ⟨1 + (1 + (4 * C) ^ 2 + Ab ^ 2), by positivity, fun x hx i j => ?_⟩
  have hcoord : ∀ k : Fin n, ∀ a : Axis, |x.ofLp k a| ≤ C := by
    intro k a
    have ha := Finset.single_le_sum (f := fun a' : Axis => |xStar.ofLp k a'|)
      (fun a' _ => abs_nonneg (xStar.ofLp k a')) (Finset.mem_univ a)
    have hk := Finset.single_le_sum
      (f := fun i' : Fin n => ∑ a' : Axis, |xStar.ofLp i' a'|)
      (fun i' _ => Finset.sum_nonneg fun a' _ => abs_nonneg (xStar.ofLp i' a'))
      (Finset.mem_univ k)
    have h2 : x.ofLp k a = xStar.ofLp k a + (x.ofLp k a - xStar.ofLp k a) := by ring
    calc |x.ofLp k a| = |xStar.ofLp k a + (x.ofLp k a - xStar.ofLp k a)| := by rw [← h2]
      _ ≤ |xStar.ofLp k a| + |x.ofLp k a - xStar.ofLp k a| := abs_add_le _ _
      _ ≤ C := by rw [hC]; linarith [hx k a]
  have hsp_norm : ∀ u : Spacetime, ‖spatial u‖ ^ 2 = ∑ a : SpaceAxis, (u a.castSucc) ^ 2 := by
    intro u
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, spatial, WithLp.ofLp_toLp]
  have hsp_le : ∀ k : Fin n, ‖Hierarchy.spatialPoints x k‖ ≤ 2 * C := by
    intro k
    change ‖spatial (x.ofLp k)‖ ≤ 2 * C
    refine sqrt_bound_of_sq_le_sq (norm_nonneg _) (by linarith) ?_
    rw [hsp_norm]
    calc ∑ a : SpaceAxis, (x.ofLp k a.castSucc) ^ 2 ≤ ∑ _a : SpaceAxis, C ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← sq_abs (x.ofLp k a.castSucc)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k a.castSucc) 2
      _ ≤ (2 * C) ^ 2 := by
          simp only [Fin.sum_univ_three]
          nlinarith [hC0]
  have hspdiff : ‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 ≤ (4 * C) ^ 2 := by
    have h1 : ‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ≤ 4 * C := by
      calc ‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖
          ≤ ‖Hierarchy.spatialPoints x j‖ + ‖Hierarchy.spatialPoints x i‖ := norm_sub_le _ _
        _ ≤ 4 * C := by linarith [hsp_le j, hsp_le i]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcd : Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i =
      ((time (x.ofLp j) - time (x.ofLp i) : ℝ) : ℂ) +
        ((r * height j - r * height i : ℝ) : ℂ) * Complex.I := by
    simp only [Hierarchy.complexShift]
    push_cast
    ring
  have hcd_norm : ‖Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i‖
      ≤ Ab := by
    rw [hcd]
    refine le_trans (norm_add_le _ _) ?_
    have hI : ‖((r * height j - r * height i : ℝ) : ℂ) * Complex.I‖
        = |r * height j - r * height i| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have ht1 : |time (x.ofLp j)| ≤ C := by simpa [time] using hcoord j timeAxis
    have ht2 : |time (x.ofLp i)| ≤ C := by simpa [time] using hcoord i timeAxis
    have hr1 : |r * height j| ≤ Ht := Finset.single_le_sum
      (f := fun i' : Fin n => |r * height i'|) (fun i' _ => abs_nonneg _) (Finset.mem_univ j)
    have hr2 : |r * height i| ≤ Ht := Finset.single_le_sum
      (f := fun i' : Fin n => |r * height i'|) (fun i' _ => abs_nonneg _) (Finset.mem_univ i)
    have ha : |time (x.ofLp j) - time (x.ofLp i)| ≤ 2 * C := by
      have h := abs_add_le (time (x.ofLp j)) (-(time (x.ofLp i)))
      rw [abs_neg, ← sub_eq_add_neg] at h
      linarith
    have hb : |r * height j - r * height i| ≤ 2 * Ht := by
      have h := abs_add_le (r * height j) (-(r * height i))
      rw [abs_neg, ← sub_eq_add_neg] at h
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, hI]
    linarith [hAb]
  have hz : ‖(1 + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ)
      - (Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i) ^ 2)‖
      ≤ 1 + (4 * C) ^ 2 + Ab ^ 2 := by
    refine le_trans (norm_sub_le _ _) ?_
    have h1 : ‖(1 : ℂ)
        + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ)‖
        ≤ 1 + (4 * C) ^ 2 := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤
          ‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2)]
      linarith [hspdiff]
    have h2 : ‖(Hierarchy.complexShift r height x j
        - Hierarchy.complexShift r height x i) ^ 2‖ ≤ Ab ^ 2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hcd_norm 2
    linarith
  exact norm_cpow_half_le (Mz := 1 + (4 * C) ^ 2 + Ab ^ 2) (by positivity) hz

private theorem prefactor_Kt_lower_bound {n : ℕ} (height : Fin n → ℝ) (r : ℝ) (xStar : Points n)
    {R_box : ℝ} (hR : 0 ≤ R_box) :
    ∃ c_pref > 0, ∀ x : Points n, (∀ i a, |x.ofLp i a - xStar.ofLp i a| ≤ R_box) →
      ∀ i j : Fin n, c_pref ≤ ‖Complex.exp (-((1 + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ) - (Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i) ^ 2) ^ ((1 / 2 : ℂ))))‖ := by
  obtain ⟨M_arg, hM0, hM⟩ := prefactor_Kt_arg_bound height r xStar hR
  refine ⟨Real.exp (-M_arg), Real.exp_pos _, fun x hx i j => ?_⟩
  rw [Complex.norm_exp, Complex.neg_re]
  refine Real.exp_le_exp.mpr ?_
  have h1 := hM x hx i j
  have h2 := Complex.abs_re_le_norm
    ((1 + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ)
      - (Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i) ^ 2)
      ^ ((1 / 2 : ℂ)))
  have h3 := le_abs_self
    ((1 + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ)
      - (Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i) ^ 2)
      ^ ((1 / 2 : ℂ))).re
  linarith

private theorem norm_Fk_prefix_bound (k : ℕ) {r_min d_min : ℝ} (hr : 0 < r_min)
    (hd : 0 < d_min) :
    ∃ B ≥ 0, ∀ w : ℂ, r_min ≤ w.im → ∀ y : ℝ, d_min ≤ |y - qK k| → ‖Fk k w y‖ ≤ B := by
  refine ⟨Real.exp (-(Mk k) ^ 2) *
      Real.exp (Real.exp (1 / d_min ^ 2) * (4 * aK k ^ 2 * r_min ^ 2)⁻¹), by positivity, ?_⟩
  intro w hw y hy
  have hwpos : 0 < w.im := lt_of_lt_of_le hr hw
  have hyne : y ≠ qK k := by
    intro h
    rw [h, sub_self, abs_zero] at hy
    linarith
  unfold Fk
  rw [if_neg hyne, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.re_ofReal_mul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hE0 : 0 ≤ Real.exp (1 / (y - qK k) ^ 2) := (Real.exp_pos _).le
  have hHk := re_Hk_le k hwpos
  have hinv : (4 * aK k ^ 2 * w.im ^ 2)⁻¹ ≤ (4 * aK k ^ 2 * r_min ^ 2)⁻¹ := by
    have h1 : 0 < aK k := aK_pos k
    have h2 : r_min ^ 2 ≤ w.im ^ 2 := pow_le_pow_left₀ hr.le hw 2
    refine inv_anti₀ (by positivity) ?_
    nlinarith
  have hMk := Mk_pos k
  have h1 : (Hk k w).re ≤ (4 * aK k ^ 2 * r_min ^ 2)⁻¹ := by linarith
  have h2 : Real.exp (1 / (y - qK k) ^ 2) * (Hk k w).re
      ≤ Real.exp (1 / (y - qK k) ^ 2) * (4 * aK k ^ 2 * r_min ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_left h1 hE0
  have h3 : Real.exp (1 / (y - qK k) ^ 2) ≤ Real.exp (1 / d_min ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : d_min ^ 2 ≤ (y - qK k) ^ 2 := by
      have h := pow_le_pow_left₀ hd.le hy 2
      rwa [sq_abs] at h
    rw [one_div, one_div]
    exact inv_anti₀ (by positivity) hsq
  have h4 : Real.exp (1 / (y - qK k) ^ 2) * (4 * aK k ^ 2 * r_min ^ 2)⁻¹
      ≤ Real.exp (1 / d_min ^ 2) * (4 * aK k ^ 2 * r_min ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  linarith

private theorem norm_Kt_upper_of_sep {n : ℕ} (height : Fin n → ℝ) (r : ℝ) (xStar : Points n)
    {R_box r_min d_min : ℝ} (hR : 0 ≤ R_box) (hr_min : 0 < r_min) (hd_min : 0 < d_min)
    (K1 : ℕ) (hK1 : ∀ k > K1, (2 : ℝ) ^ (-(k : ℤ)) ≤ r_min)
    (hr_im : ∀ i j : Fin n, i < j → r_min ≤ r * (height j - height i)) :
    ∃ C_cross : ℝ, 1 ≤ C_cross ∧ ∀ x : Points n,
      (∀ i a, |x.ofLp i a - xStar.ofLp i a| ≤ R_box) → ∀ i j : Fin n, i < j →
      (∀ k ≤ K1, d_min ≤ |spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0 - qK k|) →
      ‖Kt (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) i j‖ ≤ C_cross := by
  have hex : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, r_min ≤ w.im → ∀ y : ℝ,
      d_min ≤ |y - qK k| → ‖Fk k w y‖ ≤ B := fun k => norm_Fk_prefix_bound k hr_min hd_min
  choose B hB0 hBB using hex
  obtain ⟨M_arg, hM0, hM⟩ := prefactor_Kt_arg_bound height r xStar hR
  set S1 : ℝ := ∑ k ∈ Finset.range (K1 + 1), B k with hS1
  set S2 : ℝ := ∑' k, Real.exp (-(Mk k) ^ 2) with hS2
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun k _ => hB0 k
  have hS20 : 0 ≤ S2 := tsum_nonneg fun k => (Real.exp_pos _).le
  refine ⟨Real.exp M_arg * (1 + S1 + S2), ?_, fun x hx i j hij hsep => ?_⟩
  · have h1 : 1 ≤ Real.exp M_arg := Real.one_le_exp hM0
    have h2 : 1 ≤ 1 + S1 + S2 := by linarith
    have h3 := mul_le_mul h1 h2 (by norm_num) (by linarith)
    simpa using h3
  · unfold Kt
    set w : ℂ := Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i
      with hw
    have hwim : r_min ≤ w.im := by
      have h1 : (Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i).im
          = r * height j - r * height i := by
        simp [Hierarchy.complexShift]
      rw [hw, h1]
      linarith [hr_im i j hij]
    rw [norm_mul]
    have hpref : ‖Complex.exp (-((1 + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ) - w ^ 2) ^ ((1 / 2 : ℂ))))‖ ≤ Real.exp M_arg := by
      rw [Complex.norm_exp, Complex.neg_re]
      refine Real.exp_le_exp.mpr ?_
      have h2 := hM x hx i j
      rw [← hw] at h2
      have h3 := Complex.abs_re_le_norm
        ((1 + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ)
          - w ^ 2) ^ ((1 / 2 : ℂ)))
      have h4 := neg_abs_le
        ((1 + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ)
          - w ^ 2) ^ ((1 / 2 : ℂ))).re
      linarith
    have hF : ‖(1 : ℂ) + F w (Hierarchy.spatialPoints x i 0 + Hierarchy.spatialPoints x j 0)‖
        ≤ 1 + S1 + S2 := by
      have hy : Hierarchy.spatialPoints x i 0 + Hierarchy.spatialPoints x j 0
          = spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0 := rfl
      rw [hy]
      have hwpos : 0 < w.im := lt_of_lt_of_le hr_min hwim
      have hnorm : ∀ k : ℕ,
          ‖Fk k w (spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0)‖
            ≤ (if k ≤ K1 then B k else 0) + Real.exp (-(Mk k) ^ 2) := by
        intro k
        by_cases hk : k ≤ K1
        · rw [if_pos hk]
          have h1 := hBB k w hwim (spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0) (hsep k hk)
          have h2 : 0 ≤ Real.exp (-(Mk k) ^ 2) := (Real.exp_pos _).le
          linarith
        · rw [if_neg hk]
          have hkgt : k > K1 := by omega
          have h1 := norm_Fk_le_of_im_ge k (le_trans (hK1 k hkgt) hwim)
            (spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0)
          have h2 : 0 ≤ B k := hB0 k
          linarith
      have hnotle : ∀ k : ℕ, k ∉ Finset.range (K1 + 1) → ¬ k ≤ K1 := by
        intro k hk
        simp only [Finset.mem_range] at hk
        omega
      have hsum1 : Summable (fun k : ℕ => if k ≤ K1 then B k else 0) :=
        summable_of_ne_finset_zero (s := Finset.range (K1 + 1)) fun k hk => if_neg (hnotle k hk)
      have hsum : Summable (fun k : ℕ => ‖Fk k w (spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0)‖) :=
        (summable_Fk hwpos _).norm
      have hle1 : ‖F w (spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0)‖
          ≤ ∑' k, ‖Fk k w (spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0)‖ := by
        unfold F
        exact norm_tsum_le_tsum_norm hsum
      have hle2 : (∑' k, ‖Fk k w (spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0)‖)
          ≤ ∑' k, ((if k ≤ K1 then B k else 0) + Real.exp (-(Mk k) ^ 2)) :=
        Summable.tsum_le_tsum hnorm hsum (hsum1.add summable_exp_neg_Mk_sq)
      have htsum : (∑' k : ℕ, ((if k ≤ K1 then B k else 0) + Real.exp (-(Mk k) ^ 2)))
          = S1 + S2 := by
        rw [Summable.tsum_add hsum1 summable_exp_neg_Mk_sq, hS1, hS2]
        congr 1
        rw [tsum_eq_sum (s := Finset.range (K1 + 1)) fun k hk => if_neg (hnotle k hk)]
        exact Finset.sum_congr rfl fun k hk =>
          if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      calc ‖(1 : ℂ) + F w (spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0)‖
          ≤ ‖(1 : ℂ)‖ + ‖F w (spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0)‖ := norm_add_le _ _
        _ ≤ 1 + (S1 + S2) := by rw [norm_one]; linarith
        _ = 1 + S1 + S2 := by ring
    exact mul_le_mul hpref hF (norm_nonneg _) (Real.exp_pos _).le

private theorem exists_gamma_avoiding (m : ℕ) (c : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (qVals : Fin m → ℝ) (forb : Finset ℝ) :
    ∃ γ : Fin m → ℝ, (∀ s, γ s ∈ Set.Ioo (c s - δ / 4) (c s + δ / 4)) ∧
      ∀ (s₁ s₂ : Fin m), s₁ < s₂ → ∀ q ∈ forb,
        γ s₁ + γ s₂ ≠ q ∧ γ s₁ + (qVals s₂ - γ s₂) ≠ q ∧
          (qVals s₁ - γ s₁) + γ s₂ ≠ q ∧
          (qVals s₁ - γ s₁) + (qVals s₂ - γ s₂) ≠ q := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, fun s => Fin.elim0 s, fun s₁ => Fin.elim0 s₁⟩
  | succ m ih =>
    obtain ⟨γ', hγ'Ioo, hγ'av⟩ := ih (c ∘ Fin.castSucc) (qVals ∘ Fin.castSucc)
    set bad : Finset ℝ := Finset.univ.biUnion fun s : Fin m => forb.biUnion fun q =>
      ({q - γ' s, q - (qVals (Fin.castSucc s) - γ' s), qVals (Fin.last m) - (q - γ' s),
        qVals (Fin.last m) - (q - (qVals (Fin.castSucc s) - γ' s))} : Finset ℝ) with hbad
    have hInf : (Set.Ioo (c (Fin.last m) - δ / 4) (c (Fin.last m) + δ / 4)).Infinite :=
      Set.Ioo_infinite (by linarith)
    obtain ⟨gLast, hgLast_mem, hgLast_not⟩ := hInf.exists_notMem_finset bad
    have hmem1 : ∀ (s : Fin m) (q : ℝ), q ∈ forb → q - γ' s ∈ bad := by
      intro s q hq
      rw [hbad]
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩
    have hmem2 : ∀ (s : Fin m) (q : ℝ), q ∈ forb →
        q - (qVals (Fin.castSucc s) - γ' s) ∈ bad := by
      intro s q hq
      rw [hbad]
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩
    have hmem3 : ∀ (s : Fin m) (q : ℝ), q ∈ forb →
        qVals (Fin.last m) - (q - γ' s) ∈ bad := by
      intro s q hq
      rw [hbad]
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩
    have hmem4 : ∀ (s : Fin m) (q : ℝ), q ∈ forb →
        qVals (Fin.last m) - (q - (qVals (Fin.castSucc s) - γ' s)) ∈ bad := by
      intro s q hq
      rw [hbad]
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩
    refine ⟨Fin.snoc γ' gLast, fun s => ?_, fun s₁ s₂ h12 q hq => ?_⟩
    · by_cases hs : s.val < m
      · have hsc : s = Fin.castSucc (⟨s.val, hs⟩ : Fin m) := Fin.ext rfl
        rw [hsc, Fin.snoc_castSucc]
        exact hγ'Ioo ⟨s.val, hs⟩
      · have hsc : s = Fin.last m := Fin.ext (by
          have hlt := s.isLt
          simp only [Fin.val_last]
          omega)
        rw [hsc, Fin.snoc_last]
        exact hgLast_mem
    · have hs1 : s₁.val < m := by
        have h12' : s₁.val < s₂.val := h12
        have hlt := s₂.isLt
        omega
      have hs₁_eq : s₁ = Fin.castSucc (⟨s₁.val, hs1⟩ : Fin m) := Fin.ext rfl
      by_cases hs2 : s₂.val < m
      · have hs₂_eq : s₂ = Fin.castSucc (⟨s₂.val, hs2⟩ : Fin m) := Fin.ext rfl
        have hlt : (⟨s₁.val, hs1⟩ : Fin m) < (⟨s₂.val, hs2⟩ : Fin m) := h12
        have h := hγ'av ⟨s₁.val, hs1⟩ ⟨s₂.val, hs2⟩ hlt q hq
        rw [hs₁_eq, hs₂_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h
      · have hs₂_eq : s₂ = Fin.last m := Fin.ext (by
          have hlt := s₂.isLt
          simp only [Fin.val_last]
          omega)
        rw [hs₁_eq, hs₂_eq, Fin.snoc_castSucc, Fin.snoc_last]
        refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_, fun h4 => ?_⟩
        · apply hgLast_not
          have hg : gLast = q - γ' (⟨s₁.val, hs1⟩ : Fin m) := by linarith
          rw [hg]
          exact hmem1 (⟨s₁.val, hs1⟩ : Fin m) q hq
        · apply hgLast_not
          have hg : gLast = qVals (Fin.last m) - (q - γ' (⟨s₁.val, hs1⟩ : Fin m)) := by
            linarith
          rw [hg]
          exact hmem3 (⟨s₁.val, hs1⟩ : Fin m) q hq
        · apply hgLast_not
          have hg : gLast = q - (qVals (Fin.castSucc (⟨s₁.val, hs1⟩ : Fin m))
              - γ' (⟨s₁.val, hs1⟩ : Fin m)) := by linarith
          rw [hg]
          exact hmem2 (⟨s₁.val, hs1⟩ : Fin m) q hq
        · apply hgLast_not
          have hg : gLast = qVals (Fin.last m)
              - (q - (qVals (Fin.castSucc (⟨s₁.val, hs1⟩ : Fin m))
                - γ' (⟨s₁.val, hs1⟩ : Fin m))) := by linarith
          rw [hg]
          exact hmem4 (⟨s₁.val, hs1⟩ : Fin m) q hq

private theorem norm_one_add_F_resonant_lower (k0 K1 : ℕ) {r_min d_same : ℝ} (hr_min : 0 < r_min)
    (hd_same : 0 < d_same) (hK1 : ∀ k > K1, (2 : ℝ) ^ (-(k : ℤ)) ≤ r_min) :
    ∃ C_bg : ℝ, 0 ≤ C_bg ∧ ∀ w : ℂ, r_min ≤ w.im → w.im < etaK k0 →
      |(|w.re|) - aK k0| < w.im / 4 → ∀ y : ℝ, y ≠ qK k0 →
      (∀ k ≤ K1, k ≠ k0 → d_same ≤ |y - qK k|) →
      Real.exp (-(Mk k0) ^ 2) * Real.exp (Mk k0 * Real.exp (1 / (y - qK k0) ^ 2)) - C_bg ≤
        ‖1 + F w y‖ := by
  classical
  have hex : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, r_min ≤ w.im → ∀ y : ℝ,
      d_same ≤ |y - qK k| → ‖Fk k w y‖ ≤ B := fun k => norm_Fk_prefix_bound k hr_min hd_same
  choose B hB0 hBB using hex
  refine ⟨1 + (∑ k ∈ Finset.range (K1 + 1), B k) + (∑' k, Real.exp (-(Mk k) ^ 2)), ?_,
    fun w hwim hreta hre y hy hsep => ?_⟩
  · have h1 : (0 : ℝ) ≤ ∑ k ∈ Finset.range (K1 + 1), B k :=
      Finset.sum_nonneg fun k _ => hB0 k
    have h2 : (0 : ℝ) ≤ ∑' k, Real.exp (-(Mk k) ^ 2) :=
      tsum_nonneg fun k => (Real.exp_pos _).le
    linarith
  · have hwpos : 0 < w.im := lt_of_lt_of_le hr_min hwim
    have hsumm : Summable (fun k => Fk k w y) := summable_Fk hwpos y
    have hTsum : Summable (fun k => if k = k0 then (0 : ℂ) else Fk k w y) :=
      Summable.of_norm_bounded hsumm.norm fun k => by
        by_cases hk : k = k0
        · rw [if_pos hk, norm_zero]
          exact norm_nonneg _
        · rw [if_neg hk]
    set T : ℂ := ∑' k, (if k = k0 then (0 : ℂ) else Fk k w y) with hTdef
    have hdecomp : F w y = Fk k0 w y + T := by
      have h1 : HasSum (fun k => if k = k0 then Fk k0 w y else (0 : ℂ)) (Fk k0 w y) := by
        have h := hasSum_single (f := fun k => if k = k0 then Fk k0 w y else (0 : ℂ)) k0
          (fun b hb => if_neg hb)
        rwa [if_pos rfl] at h
      have h2 : HasSum (fun k => if k = k0 then (0 : ℂ) else Fk k w y) T := hTsum.hasSum
      have h3 := h1.add h2
      have hfun : (fun k => (if k = k0 then Fk k0 w y else (0 : ℂ)) +
          (if k = k0 then (0 : ℂ) else Fk k w y)) = fun k => Fk k w y := by
        funext k
        by_cases hk : k = k0
        · rw [if_pos hk, if_pos hk, add_zero, hk]
        · rw [if_neg hk, if_neg hk, zero_add]
      rw [hfun] at h3
      exact (h3.unique hsumm.hasSum).symm
    have hbnd : ∀ k : ℕ, ‖(if k = k0 then (0 : ℂ) else Fk k w y)‖ ≤
        (if k ≤ K1 then B k else 0) + Real.exp (-(Mk k) ^ 2) := by
      intro k
      by_cases hk : k = k0
      · rw [if_pos hk, norm_zero, hk]
        by_cases hle : k0 ≤ K1
        · rw [if_pos hle]
          linarith [hB0 k0, (Real.exp_pos (-(Mk k0) ^ 2)).le]
        · rw [if_neg hle]
          linarith [(Real.exp_pos (-(Mk k0) ^ 2)).le]
      · rw [if_neg hk]
        by_cases hle : k ≤ K1
        · rw [if_pos hle]
          have h := hBB k w hwim y (hsep k hle hk)
          linarith [h, (Real.exp_pos (-(Mk k) ^ 2)).le]
        · rw [if_neg hle]
          have hkgt : K1 < k := Nat.lt_of_not_ge hle
          have h1 := norm_Fk_le_of_im_ge k (le_trans (hK1 k hkgt) hwim) y
          have hB : 0 ≤ B k := hB0 k
          linarith [h1, hB]
    have hsum1 : Summable (fun k : ℕ => if k ≤ K1 then B k else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (K1 + 1)) fun k hk => by
        have hk' : ¬ k ≤ K1 := by
          simp only [Finset.mem_range] at hk
          omega
        exact if_neg hk'
    have hle := Summable.tsum_le_tsum hbnd hTsum.norm (hsum1.add summable_exp_neg_Mk_sq)
    have hnt : ‖T‖ ≤ (∑ k ∈ Finset.range (K1 + 1), B k) + (∑' k, Real.exp (-(Mk k) ^ 2)) := by
      have h0 : ‖T‖ ≤ ∑' k, ‖(if k = k0 then (0 : ℂ) else Fk k w y)‖ :=
        norm_tsum_le_tsum_norm hTsum.norm
      have htsum_bnd : (∑' k : ℕ, ((if k ≤ K1 then B k else 0) + Real.exp (-(Mk k) ^ 2)))
          = (∑ k ∈ Finset.range (K1 + 1), B k) + (∑' k, Real.exp (-(Mk k) ^ 2)) := by
        rw [Summable.tsum_add hsum1 summable_exp_neg_Mk_sq]
        congr 1
        rw [tsum_eq_sum (s := Finset.range (K1 + 1)) fun k hk => if_neg (by
          simp only [Finset.mem_range] at hk
          omega)]
        exact Finset.sum_congr rfl fun k hk =>
          if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [← htsum_bnd]
      exact le_trans h0 hle
    have hFk : Real.exp (-(Mk k0) ^ 2) * Real.exp (Mk k0 * Real.exp (1 / (y - qK k0) ^ 2)) ≤
        ‖Fk k0 w y‖ := norm_Fk_regime3 k0 hwpos hreta hre hy
    have h1T : ‖(1 : ℂ) + T‖ ≤ 1 + ((∑ k ∈ Finset.range (K1 + 1), B k)
        + (∑' k, Real.exp (-(Mk k) ^ 2))) := by
      have h := norm_add_le (1 : ℂ) T
      rw [norm_one] at h
      linarith
    have htri : ‖Fk k0 w y‖ - ‖(1 : ℂ) + T‖ ≤ ‖1 + F w y‖ := by
      have h := norm_sub_le (Fk k0 w y + ((1 : ℂ) + T)) ((1 : ℂ) + T)
      have hsub : Fk k0 w y + ((1 : ℂ) + T) - ((1 : ℂ) + T) = Fk k0 w y := by ring
      have hadd : Fk k0 w y + ((1 : ℂ) + T) = 1 + F w y := by rw [hdecomp]; ring
      rw [hsub, hadd] at h
      linarith
    linarith [hFk, h1T, htri, hnt]

private theorem pairing_sum_dominance {n : ℕ} {S : Finset (Fin n)} {Pstar : Finset (Fin n × Fin n)}
    (hPstar : Pstar ∈ Pairings S) (K : Fin n × Fin n → ℂ) {L C_cross : ℝ}
    (hL1 : 1 ≤ L) (hC1 : 1 ≤ C_cross)
    (hdom : 2 * ((Pairings S).card : ℝ) * C_cross ^ Pstar.card ≤ L)
    (hstar : ∀ e ∈ Pstar, L ≤ ‖K e‖)
    (hcross : ∀ e, e ∉ Pstar → (∃ P ∈ Pairings S, e ∈ P) → ‖K e‖ ≤ C_cross) :
    (1 / 2 : ℝ) * (∏ e ∈ Pstar, ‖K e‖) ≤ ‖∑ P ∈ Pairings S, ∏ e ∈ P, K e‖ := by
  classical
  have hS_card : ∀ P ∈ Pairings S, S.card = P.card * 2 := by
    intro P hP
    have hPpair : IsPairing S P := by
      simpa only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] using hP
    obtain ⟨h1, h2⟩ := hPpair
    have hS : S = P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) := by
      ext i
      constructor
      · intro hi
        obtain ⟨e, ⟨he, hie⟩, -⟩ := h2 i hi
        refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
        rcases hie with h | h <;> simp [h]
      · intro hi
        obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hie
        rcases hie with h | h
        · rw [h]; exact (h1 e he).2.1
        · rw [h]; exact (h1 e he).2.2
    have hdisj : (P : Set (Fin n × Fin n)).PairwiseDisjoint
        (fun e => ({e.1, e.2} : Finset (Fin n))) := by
      intro e₁ he₁ e₂ he₂ hne
      refine Finset.disjoint_left.mpr ?_
      intro i hi₁ hi₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hi₂
      have hiS : i ∈ S := by
        rcases hi₁ with h | h
        · rw [h]; exact (h1 e₁ he₁).2.1
        · rw [h]; exact (h1 e₁ he₁).2.2
      obtain ⟨e, ⟨he, hie⟩, huniq⟩ := h2 i hiS
      have h1' : e₁ = e := huniq e₁ ⟨he₁, by rcases hi₁ with h | h <;> simp [h]⟩
      have h2' : e₂ = e := huniq e₂ ⟨he₂, by rcases hi₂ with h | h <;> simp [h]⟩
      exact hne (h1'.trans h2'.symm)
    have hcard : ∀ e ∈ P, ({e.1, e.2} : Finset (Fin n)).card = 2 := fun e he =>
      Finset.card_pair (ne_of_lt (h1 e he).1)
    rw [hS, Finset.card_biUnion hdisj]
    have hs : ∑ e ∈ P, ({e.1, e.2} : Finset (Fin n)).card = ∑ _e ∈ P, (2 : ℕ) :=
      Finset.sum_congr rfl hcard
    rw [hs, Finset.sum_const, nsmul_eq_mul]
    simp
  have hPeq : ∀ P ∈ Pairings S, P.card = Pstar.card := by
    intro P hP
    have h1 := hS_card P hP
    have h2 := hS_card Pstar hPstar
    omega
  set A : ℝ := ∏ e ∈ Pstar, ‖K e‖ with hAdef
  have hA0 : 0 ≤ A := Finset.prod_nonneg fun e _ => norm_nonneg _
  set Rest : ℂ := ∑ P ∈ (Pairings S).erase Pstar, ∏ e ∈ P, K e with hRestdef
  have hsplit : (∏ e ∈ Pstar, K e) + Rest = ∑ P ∈ Pairings S, ∏ e ∈ P, K e := by
    rw [hRestdef]
    conv_rhs => rw [← Finset.insert_erase hPstar]
    rw [Finset.sum_insert (Finset.notMem_erase Pstar (Pairings S))]
  have hcardN : (1 : ℝ) ≤ ((Pairings S).card : ℝ) := by
    have hpos : 0 < (Pairings S).card := Finset.card_pos.mpr ⟨Pstar, hPstar⟩
    have h1 : (1 : ℕ) ≤ (Pairings S).card := hpos
    exact_mod_cast h1
  have hCcpos : (0 : ℝ) < C_cross := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hterm : ∀ P ∈ (Pairings S).erase Pstar,
      ‖∏ e ∈ P, K e‖ ≤ A / (2 * ((Pairings S).card : ℝ)) := by
    intro P hP
    have hPmem : P ∈ Pairings S := Finset.mem_of_mem_erase hP
    have hPne : P ≠ Pstar := (Finset.mem_erase.mp hP).1
    have hCne : (Pstar \ P).Nonempty := pairing_diff_nonempty hPmem hPstar hPne
    have hdisjP : Disjoint (P ∩ Pstar) (P \ Pstar) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hP_split : (∏ e ∈ P, ‖K e‖) =
        (∏ e ∈ P ∩ Pstar, ‖K e‖) * (∏ e ∈ P \ Pstar, ‖K e‖) := by
      have hsetP : (P ∩ Pstar) ∪ (P \ Pstar) = P := by
        ext e
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
        · intro h
          by_cases hp : e ∈ Pstar
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨h, hp⟩
      rw [← Finset.prod_union hdisjP, hsetP]
    have hdisjS : Disjoint (Pstar ∩ P) (Pstar \ P) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hA_split : A = (∏ e ∈ P ∩ Pstar, ‖K e‖) * (∏ e ∈ Pstar \ P, ‖K e‖) := by
      rw [hAdef]
      have hsetS : (Pstar ∩ P) ∪ (Pstar \ P) = Pstar := by
        ext e
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
        · intro h
          by_cases hp : e ∈ P
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨h, hp⟩
      calc (∏ e ∈ Pstar, ‖K e‖) = ∏ e ∈ (Pstar ∩ P) ∪ (Pstar \ P), ‖K e‖ := by
            rw [hsetS]
        _ = (∏ e ∈ Pstar ∩ P, ‖K e‖) * (∏ e ∈ Pstar \ P, ‖K e‖) := Finset.prod_union hdisjS
        _ = (∏ e ∈ P ∩ Pstar, ‖K e‖) * (∏ e ∈ Pstar \ P, ‖K e‖) := by rw [Finset.inter_comm]
    have hBmem : ∀ e ∈ P \ Pstar, ‖K e‖ ≤ C_cross := by
      intro e he
      obtain ⟨heP, heNot⟩ := Finset.mem_sdiff.mp he
      exact hcross e heNot ⟨P, hPmem, heP⟩
    have hQB : ∏ e ∈ P \ Pstar, ‖K e‖ ≤ C_cross ^ (P \ Pstar).card := by
      have hmain : ∀ T : Finset (Fin n × Fin n), (∀ e ∈ T, ‖K e‖ ≤ C_cross) →
          ∏ e ∈ T, ‖K e‖ ≤ C_cross ^ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a T ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          have h1 : ‖K a‖ ≤ C_cross := hT a (Finset.mem_insert_self a T)
          have h2 : ∏ e ∈ T, ‖K e‖ ≤ C_cross ^ T.card :=
            ih (fun e he => hT e (Finset.mem_insert_of_mem he))
          have h3 : (0 : ℝ) ≤ ∏ e ∈ T, ‖K e‖ := Finset.prod_nonneg fun e _ => norm_nonneg _
          exact le_trans (mul_le_mul h1 h2 h3 (le_of_lt hCcpos)) (le_refl _)
      exact hmain (P \ Pstar) hBmem
    have hQC : L ^ (Pstar \ P).card ≤ ∏ e ∈ Pstar \ P, ‖K e‖ := by
      have hmain : ∀ T : Finset (Fin n × Fin n), (∀ e ∈ T, L ≤ ‖K e‖) →
          L ^ T.card ≤ ∏ e ∈ T, ‖K e‖ := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a T ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          have h1 : L ≤ ‖K a‖ := hT a (Finset.mem_insert_self a T)
          have h2 : L ^ T.card ≤ ∏ e ∈ T, ‖K e‖ :=
            ih (fun e he => hT e (Finset.mem_insert_of_mem he))
          have h3 : (0 : ℝ) ≤ L ^ T.card := pow_nonneg (le_of_lt hLpos) _
          exact le_trans (mul_le_mul h1 h2 h3 (norm_nonneg _)) (le_refl _)
      exact hmain (Pstar \ P) (fun e he => hstar e (Finset.mem_sdiff.mp he).1)
    have hBcard : (P \ Pstar).card ≤ Pstar.card := by
      have h1 : (P \ Pstar).card ≤ P.card := Finset.card_le_card Finset.sdiff_subset
      have h2 := hPeq P hPmem
      omega
    have hCcard1 : 1 ≤ (Pstar \ P).card := Finset.card_pos.mpr hCne
    have hkey : (∏ e ∈ P \ Pstar, ‖K e‖) * L ≤
        (∏ e ∈ Pstar \ P, ‖K e‖) * C_cross ^ Pstar.card := by
      have s1 : (∏ e ∈ P \ Pstar, ‖K e‖) * L ≤ C_cross ^ (P \ Pstar).card * L :=
        mul_le_mul_of_nonneg_right hQB (le_of_lt hLpos)
      have s2 : C_cross ^ (P \ Pstar).card * L ≤ C_cross ^ Pstar.card * L :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hBcard) (le_of_lt hLpos)
      have s3 : L ≤ L ^ (Pstar \ P).card := by
        have h := pow_le_pow_right₀ hL1 hCcard1
        simpa using h
      have s4 : C_cross ^ Pstar.card * L ≤ C_cross ^ Pstar.card * L ^ (Pstar \ P).card :=
        mul_le_mul_of_nonneg_left s3 (pow_nonneg (le_of_lt hCcpos) _)
      have s5 : C_cross ^ Pstar.card * L ^ (Pstar \ P).card ≤
          C_cross ^ Pstar.card * (∏ e ∈ Pstar \ P, ‖K e‖) :=
        mul_le_mul_of_nonneg_left hQC (pow_nonneg (le_of_lt hCcpos) _)
      linarith
    have hfull : (∏ e ∈ P, ‖K e‖) * L ≤ A * C_cross ^ Pstar.card := by
      rw [hP_split, mul_assoc]
      calc (∏ e ∈ P ∩ Pstar, ‖K e‖) * ((∏ e ∈ P \ Pstar, ‖K e‖) * L)
          ≤ (∏ e ∈ P ∩ Pstar, ‖K e‖) * ((∏ e ∈ Pstar \ P, ‖K e‖) * C_cross ^ Pstar.card) :=
            mul_le_mul_of_nonneg_left hkey (Finset.prod_nonneg fun e _ => norm_nonneg _)
        _ = ((∏ e ∈ P ∩ Pstar, ‖K e‖) * (∏ e ∈ Pstar \ P, ‖K e‖)) * C_cross ^ Pstar.card := by
            ring
        _ = A * C_cross ^ Pstar.card := by rw [← hA_split]
    have hpos2 : 0 < 2 * ((Pairings S).card : ℝ) := by linarith
    have hstep1 : (∏ e ∈ P, ‖K e‖) * (2 * ((Pairings S).card : ℝ) * C_cross ^ Pstar.card) ≤
        A * C_cross ^ Pstar.card := by
      have h0 : (∏ e ∈ P, ‖K e‖) * (2 * ((Pairings S).card : ℝ) * C_cross ^ Pstar.card)
          ≤ (∏ e ∈ P, ‖K e‖) * L :=
        mul_le_mul_of_nonneg_left hdom (Finset.prod_nonneg fun e _ => norm_nonneg _)
      linarith [hfull]
    have hstep2 : (∏ e ∈ P, ‖K e‖) * (2 * ((Pairings S).card : ℝ)) ≤ A := by
      have hCpow : 0 < C_cross ^ Pstar.card := pow_pos hCcpos _
      have h1 : ((∏ e ∈ P, ‖K e‖) * (2 * ((Pairings S).card : ℝ))) * C_cross ^ Pstar.card
          ≤ A * C_cross ^ Pstar.card := by
        rw [mul_assoc]
        exact hstep1
      exact le_of_mul_le_mul_right h1 hCpow
    have hnormP : ‖∏ e ∈ P, K e‖ = ∏ e ∈ P, ‖K e‖ := norm_prod P K
    rw [hnormP]
    exact (le_div_iff₀ hpos2).mpr hstep2
  have hsum_rest : ‖Rest‖ ≤ A / 2 := by
    have h1 : ‖Rest‖ ≤ ∑ P ∈ (Pairings S).erase Pstar, ‖∏ e ∈ P, K e‖ := by
      rw [hRestdef]
      exact norm_sum_le _ _
    have h2 : ∑ P ∈ (Pairings S).erase Pstar, ‖∏ e ∈ P, K e‖
        ≤ ∑ _P ∈ (Pairings S).erase Pstar, (A / (2 * ((Pairings S).card : ℝ))) :=
      Finset.sum_le_sum hterm
    have h3 : ∑ _P ∈ (Pairings S).erase Pstar, (A / (2 * ((Pairings S).card : ℝ)))
        = (((Pairings S).card : ℝ) - 1) * (A / (2 * ((Pairings S).card : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard' : ((Pairings S).erase Pstar).card = (Pairings S).card - 1 :=
        Finset.card_erase_of_mem hPstar
      rw [hcard']
      have h1 : (1 : ℕ) ≤ (Pairings S).card := Finset.card_pos.mpr ⟨Pstar, hPstar⟩
      rw [Nat.cast_sub h1]
      norm_num
    have h4 : (((Pairings S).card : ℝ) - 1) * (A / (2 * ((Pairings S).card : ℝ))) ≤ A / 2 := by
      have hpos2 : 0 < 2 * ((Pairings S).card : ℝ) := by linarith
      have hfac : (((Pairings S).card : ℝ) - 1) / (2 * ((Pairings S).card : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos2 (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      calc (((Pairings S).card : ℝ) - 1) * (A / (2 * ((Pairings S).card : ℝ)))
          = A * ((((Pairings S).card : ℝ) - 1) / (2 * ((Pairings S).card : ℝ))) := by ring
        _ ≤ A * (1 / 2) := mul_le_mul_of_nonneg_left hfac hA0
        _ = A / 2 := by ring
    linarith
  have htri : A - ‖Rest‖ ≤ ‖∑ P ∈ Pairings S, ∏ e ∈ P, K e‖ := by
    have h1 := norm_sub_le (∑ P ∈ Pairings S, ∏ e ∈ P, K e) Rest
    have hsub : (∑ P ∈ Pairings S, ∏ e ∈ P, K e) - Rest = ∏ e ∈ Pstar, K e := by
      rw [← hsplit]; ring
    have hAeq : ‖∏ e ∈ Pstar, K e‖ = A := by rw [hAdef, norm_prod]
    rw [hsub, hAeq] at h1
    linarith
  linarith [htri, hsum_rest, hA0]

private theorem exists_small_rho_blowup {m : ℕ} (hm : 0 < m) {c_const ρ_max M : ℝ}
    (hc : 0 < c_const) (hρmax : 0 < ρ_max) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ_max ∧
      M ≤ c_const * (ρ / 4) ^ (2 * m) * Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2)) := by
  set C0 : ℝ := max M 1 / c_const * (4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ) + 1 with hC0def
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hmax1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
  have hMmax : M ≤ max M 1 := le_max_left M 1
  have hC0ge : (1 : ℝ) ≤ C0 := by
    have hpos : 0 ≤ max M 1 / c_const * (4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ) := by
      have h1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one hmax1
      positivity
    rw [hC0def]; linarith
  have hC0pos : (0 : ℝ) < C0 := lt_of_lt_of_le zero_lt_one hC0ge
  have hsqrtpos : 0 < Real.sqrt C0 := Real.sqrt_pos.mpr hC0pos
  set ρ : ℝ := min (ρ_max / 2) (min 1 (1 / Real.sqrt C0)) with hρdef
  have hρ1 : ρ ≤ ρ_max / 2 := min_le_left _ _
  have hρ2 : ρ ≤ min 1 (1 / Real.sqrt C0) := min_le_right _ _
  have hρle1 : ρ ≤ 1 := le_trans hρ2 (min_le_left _ _)
  have hρleinv : ρ ≤ 1 / Real.sqrt C0 := le_trans hρ2 (min_le_right _ _)
  have hρpos : 0 < ρ := by
    rw [hρdef]
    exact lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have hρlt : ρ < ρ_max := by linarith
  have hρsq : ρ ^ 2 ≤ 1 / C0 := by
    have h1 : ρ ^ 2 ≤ (1 / Real.sqrt C0) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hρleinv hρleinv hρpos.le (by positivity)
    have h2 : (1 / Real.sqrt C0) ^ 2 = 1 / C0 := by
      rw [div_pow, one_pow, Real.sq_sqrt hC0pos.le]
    linarith
  set u : ℝ := 1 / ρ ^ 2 with hudef
  have hρ2pos : 0 < ρ ^ 2 := pow_pos hρpos 2
  have hu_pos : 0 < u := by rw [hudef]; positivity
  have hu_ge : C0 ≤ u := by
    rw [hudef]
    rw [le_div_iff₀ hρ2pos]
    have h1 : ρ ^ 2 * C0 ≤ 1 := (le_div_iff₀ hC0pos).mp hρsq
    linarith [h1]
  have hu1 : (1 : ℝ) ≤ u := le_trans hC0ge hu_ge
  have hρpow : ρ ^ (2 * m) = 1 / u ^ m := by
    have h1 : ρ ^ (2 * m) = (ρ ^ 2) ^ m := by rw [← pow_mul]
    have h2 : ρ ^ 2 = 1 / u := by
      rw [hudef, one_div_one_div]
    rw [h1, h2, one_div_pow]
  have hexp_lb : u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_pos.le (m + 1)
  have hexp_le : Real.exp u ≤ Real.exp (2 * (m : ℝ) * Real.exp u) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have h1' : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have h2 : Real.exp u ≤ 2 * (m : ℝ) * Real.exp u :=
      le_mul_of_one_le_left (Real.exp_pos u).le h1'
    linarith
  have hM_bound : M ≤ c_const * ((1 / (4 : ℝ) ^ (2 * m)) * (1 / u ^ m)) *
      (u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
    have hfac : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by positivity
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (2 * m) := by positivity
    have hden : (0 : ℝ) < (4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ) := by positivity
    have hkey : c_const / ((4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ)) * (C0 - 1)
        = max M 1 := by
      rw [hC0def]
      have hcne : c_const ≠ 0 := ne_of_gt hc
      have hdne : (4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ) ≠ 0 := ne_of_gt hden
      field_simp
      ring
    have h1 : M ≤ c_const / ((4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ)) * (C0 - 1) := by
      rw [hkey]; exact hMmax
    have hstep : c_const / ((4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ)) * (C0 - 1)
        ≤ c_const / ((4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ)) * u := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have hEq : c_const / ((4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ)) * u
        = c_const * ((1 / (4 : ℝ) ^ (2 * m)) * (1 / u ^ m)) *
          (u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
      have hcne : c_const ≠ 0 := ne_of_gt hc
      have hdne : (4 : ℝ) ^ (2 * m) * (Nat.factorial (m + 1) : ℝ) ≠ 0 := ne_of_gt hden
      have hune : u ≠ 0 := ne_of_gt hu_pos
      have hfne : (Nat.factorial (m + 1) : ℝ) ≠ 0 := ne_of_gt hfac
      have hmne : u ^ m ≠ 0 := pow_ne_zero m hune
      field_simp
      ring
    linarith
  refine ⟨ρ, hρpos, hρlt, ?_⟩
  have hpow' : (ρ / 4) ^ (2 * m) = (1 / (4 : ℝ) ^ (2 * m)) * (1 / u ^ m) := by
    rw [div_pow, hρpow]
    ring
  have h4 : (0 : ℝ) < (4 : ℝ) ^ (2 * m) := by positivity
  have hu : (0 : ℝ) < u ^ m := pow_pos hu_pos m
  have hfac : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by positivity
  calc M ≤ c_const * ((1 / (4 : ℝ) ^ (2 * m)) * (1 / u ^ m)) *
        (u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := hM_bound
      _ ≤ c_const * ((1 / (4 : ℝ) ^ (2 * m)) * (1 / u ^ m)) * Real.exp u := by
          refine mul_le_mul_of_nonneg_left hexp_lb ?_
          have : (0 : ℝ) ≤ (1 / (4 : ℝ) ^ (2 * m)) * (1 / u ^ m) := by positivity
          exact mul_nonneg hc.le this
      _ = c_const * (ρ / 4) ^ (2 * m) * Real.exp u := by rw [hpow']
      _ ≤ c_const * (ρ / 4) ^ (2 * m) *
          Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left hexp_le ?_
          have hpowpos : (0 : ℝ) ≤ (ρ / 4) ^ (2 * m) := by positivity
          exact mul_nonneg hc.le hpowpos

/-! ## Increment M6b-3: final assembly helpers -/

private theorem card_eq_mul_two_of_isPairing {n : ℕ} {S : Finset (Fin n)}
    {P : Finset (Fin n × Fin n)} (hP : IsPairing S P) : S.card = P.card * 2 := by
  classical
  obtain ⟨h1, h2⟩ := hP
  have hS : S = P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) := by
    ext i
    constructor
    · intro hi
      obtain ⟨e, ⟨he, hie⟩, -⟩ := h2 i hi
      refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
      rcases hie with h | h <;> simp [h]
    · intro hi
      obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hie
      rcases hie with h | h
      · rw [h]; exact (h1 e he).2.1
      · rw [h]; exact (h1 e he).2.2
  have hdisj : (P : Set (Fin n × Fin n)).PairwiseDisjoint
      (fun e => ({e.1, e.2} : Finset (Fin n))) := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr ?_
    intro i hi₁ hi₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hi₂
    have hiS : i ∈ S := by
      rcases hi₁ with h | h
      · rw [h]; exact (h1 e₁ he₁).2.1
      · rw [h]; exact (h1 e₁ he₁).2.2
    obtain ⟨e, ⟨he, hie⟩, huniq⟩ := h2 i hiS
    have h1' : e₁ = e := huniq e₁ ⟨he₁, by rcases hi₁ with h | h <;> simp [h]⟩
    have h2' : e₂ = e := huniq e₂ ⟨he₂, by rcases hi₂ with h | h <;> simp [h]⟩
    exact hne (h1'.trans h2'.symm)
  have hcard : ∀ e ∈ P, ({e.1, e.2} : Finset (Fin n)).card = 2 := fun e he =>
    Finset.card_pair (ne_of_lt (h1 e he).1)
  rw [hS, Finset.card_biUnion hdisj]
  have hs : ∑ e ∈ P, ({e.1, e.2} : Finset (Fin n)).card = ∑ _e ∈ P, (2 : ℕ) :=
    Finset.sum_congr rfl hcard
  rw [hs, Finset.sum_const, nsmul_eq_mul]
  simp

private theorem volume_hybrid_box {n : ℕ} (S : Finset (Fin n)) (c0 : Fin n → Axis → ℝ)
    {ρ w_c : ℝ} (hρ : 0 < ρ) (hwc : 0 < w_c) :
    volume (coordBox (fun i a => c0 i a)
        (fun i a => c0 i a + (if i ∈ S ∧ a = (0 : Fin 4) then ρ / 4 else w_c)))
      = ENNReal.ofReal (w_c ^ (4 * n - S.card) * (ρ / 4) ^ S.card) := by
  classical
  rw [volume_coordBox]
  have hw : ∀ (i : Fin n) (a : Axis), 0 ≤ (if i ∈ S ∧ a = (0 : Fin 4) then ρ / 4 else w_c) := by
    intro i a
    split_ifs
    · exact div_nonneg hρ.le (by norm_num)
    · exact hwc.le
  have hdiff : ∀ (i : Fin n) (a : Axis),
      c0 i a + (if i ∈ S ∧ a = (0 : Fin 4) then ρ / 4 else w_c) - c0 i a
        = (if i ∈ S ∧ a = (0 : Fin 4) then ρ / 4 else w_c) := fun i a => by ring
  simp only [hdiff]
  have hreal : (∏ i : Fin n, ∏ a : Axis,
      (if i ∈ S ∧ a = (0 : Fin 4) then ρ / 4 else w_c))
      = w_c ^ (4 * n - S.card) * (ρ / 4) ^ S.card := by
    have hinner : ∀ i : Fin n,
        (∏ a : Axis, (if i ∈ S ∧ a = (0 : Fin 4) then ρ / 4 else w_c)) =
          if i ∈ S then (ρ / 4) * w_c ^ 3 else w_c ^ 4 := by
      intro i
      rw [Fin.prod_univ_four]
      by_cases hi : i ∈ S <;> simp [hi, Fin.ext_iff] <;> ring
    simp_rw [hinner]
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
      (fun i => i ∈ S) (fun i => if i ∈ S then (ρ / 4) * w_c ^ 3 else w_c ^ 4)
    rw [← hsplit]
    have hf1 : (Finset.univ : Finset (Fin n)).filter (fun i => i ∈ S) = S := by ext i; simp
    have hf2 : (Finset.univ : Finset (Fin n)).filter (fun i => ¬ i ∈ S) = Sᶜ := by ext i; simp
    rw [hf1, hf2]
    have h1 : (∏ i ∈ S, (if i ∈ S then (ρ / 4) * w_c ^ 3 else w_c ^ 4))
        = ((ρ / 4) * w_c ^ 3) ^ S.card := by
      rw [Finset.prod_congr rfl (fun i hi => if_pos hi), Finset.prod_const]
    have h2 : (∏ i ∈ Sᶜ, (if i ∈ S then (ρ / 4) * w_c ^ 3 else w_c ^ 4))
        = (w_c ^ 4) ^ (n - S.card) := by
      rw [Finset.prod_congr rfl (fun i hi => if_neg (by simpa [Finset.mem_compl] using hi)),
        Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    rw [h1, h2, mul_pow, ← pow_mul, ← pow_mul]
    have hcard_le : S.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hexp : 3 * S.card + 4 * (n - S.card) = 4 * n - S.card := by omega
    calc (ρ / 4) ^ S.card * w_c ^ (3 * S.card) * w_c ^ (4 * (n - S.card))
        = (w_c ^ (3 * S.card) * w_c ^ (4 * (n - S.card))) * (ρ / 4) ^ S.card := by ring
      _ = w_c ^ (3 * S.card + 4 * (n - S.card)) * (ρ / 4) ^ S.card := by rw [← pow_add]
      _ = w_c ^ (4 * n - S.card) * (ρ / 4) ^ S.card := by rw [hexp]
  calc (∏ i : Fin n, ∏ a : Axis,
        ENNReal.ofReal (if i ∈ S ∧ a = (0 : Fin 4) then ρ / 4 else w_c))
      = ∏ i : Fin n, ENNReal.ofReal
          (∏ a : Axis, (if i ∈ S ∧ a = (0 : Fin 4) then ρ / 4 else w_c)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_prod_of_nonneg]
        intro a _
        exact hw i a
    _ = ENNReal.ofReal (∏ i : Fin n, ∏ a : Axis,
          (if i ∈ S ∧ a = (0 : Fin 4) then ρ / 4 else w_c)) := by
        rw [ENNReal.ofReal_prod_of_nonneg]
        intro i _
        exact Finset.prod_nonneg fun a _ => hw i a
    _ = ENNReal.ofReal (w_c ^ (4 * n - S.card) * (ρ / 4) ^ S.card) := by
        rw [hreal]

private theorem tensorTest_box_lower {n : ℕ} (tests : Fin n → YangMills.TestFunction)
    (uStar : Fin n → Spacetime) (hne : ∀ i, tests i (uStar i) ≠ 0) :
    ∃ δ c_test : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c_test ∧
      ∀ x : Points n, (∀ i a, |x.ofLp i a - (uStar i).ofLp a| < δ) →
        c_test ≤ ‖Hierarchy.tensorTest tests x‖ := by
  have hcont : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ u : Spacetime,
      dist u (uStar i) < ε → ‖tests i (uStar i)‖ / 2 ≤ ‖tests i u‖ := by
    intro i
    have hpos : 0 < ‖tests i (uStar i)‖ / 2 := half_pos (norm_pos_iff.mpr (hne i))
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp (tests i).continuous.continuousAt
      (‖tests i (uStar i)‖ / 2) hpos
    refine ⟨ε, hε, fun u hu => ?_⟩
    have hdist : ‖tests i u - tests i (uStar i)‖ < ‖tests i (uStar i)‖ / 2 := by
      simpa [dist_eq_norm] using hball hu
    have htri := norm_sub_norm_le (tests i (uStar i)) (tests i u)
    rw [norm_sub_rev] at htri
    linarith
  choose ε hεpos hεbnd using hcont
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1, zero_lt_one, le_refl 1, zero_lt_one, fun x _ => ?_⟩
    simp [Hierarchy.tensorTest]
  · have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    set δ : ℝ := (Finset.univ : Finset (Fin n)).inf' hne_univ (fun i => min 1 (ε i / 4)) with hδdef
    have hδpos : 0 < δ := by
      rw [hδdef, Finset.lt_inf'_iff]
      intro i _
      exact lt_min zero_lt_one (by linarith [hεpos i])
    have hδle1 : δ ≤ 1 := by
      obtain ⟨i0, hi0⟩ := hne_univ
      exact le_trans (Finset.inf'_le (fun i => min 1 (ε i / 4)) hi0) (min_le_left _ _)
    have hδle : ∀ i : Fin n, δ ≤ ε i / 4 := fun i =>
      le_trans (Finset.inf'_le (fun j => min 1 (ε j / 4)) (Finset.mem_univ i)) (min_le_right _ _)
    refine ⟨δ, ∏ i : Fin n, (‖tests i (uStar i)‖ / 2), hδpos, hδle1,
      Finset.prod_pos fun i _ => half_pos (norm_pos_iff.mpr (hne i)), fun x hx => ?_⟩
    rw [Hierarchy.tensorTest, norm_prod]
    refine Finset.prod_le_prod (fun i _ => le_of_lt (half_pos (norm_pos_iff.mpr (hne i)))) fun i _ => ?_
    apply hεbnd i
    rw [dist_eq_norm]
    have hsq : ‖x.ofLp i - uStar i‖ ^ 2 < (ε i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ a : Axis, ‖(x.ofLp i - uStar i) a‖ ^ 2 < δ ^ 2 := by
        intro a
        have hsub : (x.ofLp i - uStar i) a = x.ofLp i a - (uStar i).ofLp a := rfl
        rw [hsub, Real.norm_eq_abs, sq_abs]
        have hlt := hx i a
        have habs : |x.ofLp i a - (uStar i).ofLp a| ^ 2 < δ ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg (x.ofLp i a - (uStar i).ofLp a)]) hlt
        rwa [sq_abs] at habs
      have hsum : (∑ a : Axis, ‖(x.ofLp i - uStar i) a‖ ^ 2) < ∑ _a : Axis, δ ^ 2 :=
        Finset.sum_lt_sum_of_nonempty ⟨(0 : Fin 4), Finset.mem_univ _⟩ (fun a _ => hterm a)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
      have h4 : (4 : ℝ) * δ ^ 2 ≤ (4 : ℝ) * (ε i / 4) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδpos.le (hδle i) 2) (by norm_num)
      have hεp := hεpos i
      nlinarith
    have hpos_e := hεpos i
    nlinarith [norm_nonneg (x.ofLp i - uStar i)]

private theorem TC_boundary_box_pointwise_lower {n m : ℕ} (v : Fin n → TC.Tag)
    (height : Fin n → ℝ) (tests : Fin n → YangMills.TestFunction)
    (uStar : Fin n → Spacetime) (xStar : Points n)
    (hxStar_eq : ∀ i a, xStar.ofLp i a = (uStar i).ofLp a)
    {δ c_test c_NZ r r_min d_sep c_pref C_cross E_min c_res w_c ρ L_val : ℝ}
    (hδpos : 0 < δ) (hc_test : 0 < c_test) (hc_NZ_pos : 0 < c_NZ)
    (hc_NZ_eq : c_NZ = ‖∏ i ∈ NZC v, labelValC (v i)‖)
    (hcres_def : c_res = c_pref * (E_min / 2))
    (hwc_δ : w_c ≤ δ / 4) (hwc_r : w_c ≤ r_min / 8)
    (hρpos : 0 < ρ) (hρ_δ : ρ < δ / 4) (hρ_d : ρ < d_sep / 2)
    (hL_def : L_val = c_res * Real.exp (2 * Real.exp (1 / ρ ^ 2)))
    (hL1 : 1 ≤ L_val) (hC_cross1 : 1 ≤ C_cross) (hEmin_pos : 0 < E_min)
    (Pstar : Finset (Fin n × Fin n)) (hPstar : Pstar ∈ Pairings (ZC v))
    (hmdef : m = Pstar.card)
    (hdom : 2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ Pstar.card ≤ L_val)
    (eP : Fin m ≃ Pstar)
    (iS jS : Fin m → Fin n) (hiS_eq : ∀ s, iS s = (eP s).1.1) (hjS_eq : ∀ s, jS s = (eP s).1.2)
    (hiS_lt_jS : ∀ s, iS s < jS s)
    (hcover : ∀ i ∈ ZC v, ∃ s : Fin m, i = iS s ∨ i = jS s)
    (kS : Fin m → ℕ) (K1 : ℕ)
    (τ_i τ_j : Fin m → ℝ) (hτ_diff : ∀ s, |τ_j s - τ_i s| = aK (kS s))
    (γ : Fin m → ℝ)
    (cCenter : Fin n → Axis → ℝ)
    (hcC_iS0 : ∀ s, cCenter (iS s) 0 = γ s)
    (hcC_jS0 : ∀ s, cCenter (jS s) 0 = qK (kS s) - γ s)
    (hcC_near : ∀ i a, |cCenter i a - (uStar i).ofLp a| < δ / 2)
    (y0 : Fin n → ℝ) (hy0_def : ∀ i, y0 i = cCenter i 0)
    (hy0_same : ∀ s, y0 (iS s) + y0 (jS s) = qK (kS s))
    (hy0_cross_ne : ∀ i j : Fin n, i < j → i ∈ ZC v → j ∈ ZC v → (i, j) ∉ Pstar →
      ∀ k ≤ K1, y0 i + y0 j ≠ qK k)
    (hd_sep_le : ∀ (i j : Fin n) (k : ℕ), k ≤ K1 → y0 i + y0 j ≠ qK k →
      2 * d_sep ≤ |y0 i + y0 j - qK k|)
    (hr_im : ∀ i j : Fin n, i < j → r_min ≤ r * (height j - height i))
    (hr_eta : ∀ s : Fin m, r * (height (jS s) - height (iS s)) < etaK (kS s))
    (htest_bnd : ∀ x : Points n, (∀ i a, |x.ofLp i a - (uStar i).ofLp a| < δ) →
      c_test ≤ ‖Hierarchy.tensorTest tests x‖)
    (hpref_bnd : ∀ x : Points n, (∀ i a, |x.ofLp i a - xStar.ofLp i a| ≤ δ) → ∀ i j : Fin n,
      c_pref ≤ ‖Complex.exp (-((1 + ((‖Hierarchy.spatialPoints x j - Hierarchy.spatialPoints x i‖ ^ 2 : ℝ) : ℂ) -
        (Hierarchy.complexShift r height x j - Hierarchy.complexShift r height x i) ^ 2) ^ ((1 / 2 : ℂ))))‖)
    (hcross_bnd : ∀ x : Points n, (∀ i a, |x.ofLp i a - xStar.ofLp i a| ≤ δ) → ∀ i j : Fin n, i < j →
      (∀ k ≤ K1, d_sep ≤ |spatial (x.ofLp i) 0 + spatial (x.ofLp j) 0 - qK k|) →
      ‖Kt (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) i j‖ ≤ C_cross)
    (C_bg : Fin m → ℝ)
    (hC_bg_bnd : ∀ s : Fin m, ∀ w : ℂ, r_min ≤ w.im → w.im < etaK (kS s) →
      |(|w.re|) - aK (kS s)| < w.im / 4 → ∀ y : ℝ, y ≠ qK (kS s) →
      (∀ k ≤ K1, k ≠ kS s → d_sep ≤ |y - qK k|) →
      Real.exp (-(Mk (kS s)) ^ 2) *
        Real.exp (Mk (kS s) * Real.exp (1 / (y - qK (kS s)) ^ 2)) - C_bg s ≤ ‖1 + F w y‖)
    (hEmin_le : ∀ s : Fin m, E_min ≤ Real.exp (-(Mk (kS s)) ^ 2))
    (hCbg_le : ∀ s : Fin m, C_bg s ≤ (E_min / 2) * Real.exp (2 * Real.exp (1 / ρ ^ 2)))
    (x : Points n)
    (hx_iS0 : ∀ s : Fin m, γ s - ρ / 8 < x.ofLp (iS s) 0 ∧ x.ofLp (iS s) 0 < γ s + ρ / 8)
    (hx_jS0 : ∀ s : Fin m, qK (kS s) - γ s + 5 * ρ / 8 < x.ofLp (jS s) 0 ∧
      x.ofLp (jS s) 0 < qK (kS s) - γ s + 7 * ρ / 8)
    (hx_other0 : ∀ i : Fin n, i ∉ ZC v →
      cCenter i 0 - w_c / 2 < x.ofLp i 0 ∧ x.ofLp i 0 < cCenter i 0 + w_c / 2)
    (hx_iSt : ∀ s : Fin m, τ_i s - w_c / 2 < x.ofLp (iS s) timeAxis ∧
      x.ofLp (iS s) timeAxis < τ_i s + w_c / 2)
    (hx_jSt : ∀ s : Fin m, τ_j s - w_c / 2 < x.ofLp (jS s) timeAxis ∧
      x.ofLp (jS s) timeAxis < τ_j s + w_c / 2)
    (hx_other : ∀ (i : Fin n) (a : Axis), a ≠ (0 : Fin 4) →
      cCenter i a - w_c / 2 < x.ofLp i a ∧ x.ofLp i a < cCenter i a + w_c / 2) :
    c_NZ * c_test * (1 / 2) * c_res ^ m * Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2)) ≤
      ‖TC.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x‖ := by
  have hx_in_delta : ∀ (i : Fin n) (a : Axis), |x.ofLp i a - (uStar i).ofLp a| < δ := by
    intro i a
    have hcc := hcC_near i a
    rw [abs_lt] at hcc ⊢
    by_cases ha0 : a = (0 : Fin 4)
    · subst ha0
      by_cases hiZ : i ∈ ZC v
      · obtain ⟨s, rfl | rfl⟩ := hcover i hiZ
        · obtain ⟨hlo, hhi⟩ := hx_iS0 s
          rw [hcC_iS0 s] at hcc
          constructor <;> linarith only [hlo, hhi, hcc.1, hcc.2, hρpos, hρ_δ, hδpos]
        · obtain ⟨hlo, hhi⟩ := hx_jS0 s
          rw [hcC_jS0 s] at hcc
          constructor <;> linarith only [hlo, hhi, hcc.1, hcc.2, hρpos, hρ_δ, hδpos]
      · obtain ⟨hlo, hhi⟩ := hx_other0 i hiZ
        constructor <;> linarith only [hlo, hhi, hcc.1, hcc.2, hwc_δ, hδpos]
    · obtain ⟨hlo, hhi⟩ := hx_other i a ha0
      constructor <;> linarith only [hlo, hhi, hcc.1, hcc.2, hwc_δ, hδpos]
  have hx_le_delta : ∀ (i : Fin n) (a : Axis), |x.ofLp i a - xStar.ofLp i a| ≤ δ := by
    intro i a
    rw [hxStar_eq i a]
    exact (hx_in_delta i a).le
  have hx_y0_near : ∀ i ∈ ZC v, |spatial (x.ofLp i) 0 - y0 i| < ρ := by
    intro i hiZ
    have hsp : spatial (x.ofLp i) 0 = x.ofLp i 0 := rfl
    rw [hsp, hy0_def i, abs_lt]
    obtain ⟨s, rfl | rfl⟩ := hcover i hiZ
    · obtain ⟨hlo, hhi⟩ := hx_iS0 s
      rw [hcC_iS0 s]
      constructor <;> linarith only [hlo, hhi, hρpos]
    · obtain ⟨hlo, hhi⟩ := hx_jS0 s
      rw [hcC_jS0 s]
      constructor <;> linarith only [hlo, hhi, hρpos]
  have hstar : ∀ e ∈ Pstar,
      L_val ≤ ‖Kt (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) e.1 e.2‖ := by
    intro e heP
    set s : Fin m := eP.symm ⟨e, heP⟩
    have he1 : e.1 = iS s := by rw [hiS_eq s]; simp [s]
    have he2 : e.2 = jS s := by rw [hjS_eq s]; simp [s]
    rw [he1, he2]
    unfold Kt
    rw [norm_mul]
    set w : ℂ := Hierarchy.complexShift r height x (jS s) -
      Hierarchy.complexShift r height x (iS s) with hw_def
    set ys : ℝ := Hierarchy.spatialPoints x (iS s) 0 +
      Hierarchy.spatialPoints x (jS s) 0 with hys_def
    have hpref := hpref_bnd x hx_le_delta (iS s) (jS s)
    have hwim_eq : w.im = r * (height (jS s) - height (iS s)) := by
      rw [hw_def]; simp [Hierarchy.complexShift]; ring
    have hwre_eq : w.re = time (x.ofLp (jS s)) - time (x.ofLp (iS s)) := by
      rw [hw_def]; simp [Hierarchy.complexShift]
    have hwim_ge : r_min ≤ w.im := by rw [hwim_eq]; exact hr_im _ _ (hiS_lt_jS s)
    have hwim_lt : w.im < etaK (kS s) := by rw [hwim_eq]; exact hr_eta s
    have hwre_near : |(|w.re|) - aK (kS s)| < w.im / 4 := by
      rw [← hτ_diff s]
      have h1 : |(|w.re|) - (|τ_j s - τ_i s|)| ≤ |w.re - (τ_j s - τ_i s)| :=
        abs_abs_sub_abs_le_abs_sub w.re (τ_j s - τ_i s)
      obtain ⟨hti1, hti2⟩ := hx_iSt s
      obtain ⟨htj1, htj2⟩ := hx_jSt s
      have hdiff : |w.re - (τ_j s - τ_i s)| < w_c := by
        rw [hwre_eq]
        change |(x.ofLp (jS s) timeAxis - x.ofLp (iS s) timeAxis) - (τ_j s - τ_i s)| < w_c
        rw [abs_lt]
        constructor <;> linarith only [hti1, hti2, htj1, htj2]
      linarith only [h1, hdiff, hwc_r, hwim_ge, abs_nonneg (w.re - (τ_j s - τ_i s))]
    obtain ⟨hy_i_lo, hy_i_hi⟩ := hx_iS0 s
    obtain ⟨hy_j_lo, hy_j_hi⟩ := hx_jS0 s
    have hys_eq : ys = x.ofLp (iS s) 0 + x.ofLp (jS s) 0 := rfl
    have hys_lo : qK (kS s) + ρ / 2 < ys := by
      rw [hys_eq]; linarith only [hy_i_lo, hy_j_lo]
    have hys_hi : ys < qK (kS s) + ρ := by
      rw [hys_eq]; linarith only [hy_i_hi, hy_j_hi]
    have hys_ne : ys ≠ qK (kS s) := ne_of_gt (by linarith only [hys_lo, hρpos])
    have hys_sep : ∀ k ≤ K1, k ≠ kS s → d_sep ≤ |ys - qK k| := by
      intro k hk hne
      have hneq : y0 (iS s) + y0 (jS s) ≠ qK k := by
        rw [hy0_same s]
        exact fun h => hne (qK_injective h.symm)
      have h2d := hd_sep_le (iS s) (jS s) k hk hneq
      rw [hy0_same s] at h2d
      have htri := abs_sub_abs_le_abs_sub (qK (kS s) - qK k) (qK (kS s) - ys)
      have hsub : (qK (kS s) - qK k) - (qK (kS s) - ys) = ys - qK k := by ring
      rw [hsub, abs_sub_comm (qK (kS s)) ys] at htri
      have hys_diff : |ys - qK (kS s)| < ρ := by
        rw [abs_of_pos (by linarith only [hys_lo, hρpos])]
        linarith only [hys_hi]
      linarith only [h2d, htri, hys_diff, hρ_d, hρpos]
    have hF_lb := hC_bg_bnd s w hwim_ge hwim_lt hwre_near ys hys_ne hys_sep
    have hys_sq : (ys - qK (kS s)) ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hys_lo, hρpos]) (by linarith only [hys_hi]) 2
    have hinv_le : 1 / ρ ^ 2 ≤ 1 / (ys - qK (kS s)) ^ 2 := by
      rw [one_div, one_div]
      exact inv_anti₀ (pow_pos (by linarith only [hys_lo, hρpos]) 2) hys_sq
    have hexp_ge : Real.exp (2 * Real.exp (1 / ρ ^ 2)) ≤
        Real.exp (Mk (kS s) * Real.exp (1 / (ys - qK (kS s)) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.exp (1 / ρ ^ 2) ≤ Real.exp (1 / (ys - qK (kS s)) ^ 2) :=
        Real.exp_le_exp.mpr hinv_le
      have h2 : (2 : ℝ) ≤ Mk (kS s) := two_le_Mk (kS s)
      exact mul_le_mul h2 h1 (Real.exp_pos _).le (by linarith only [h2])
    have h1F : (E_min / 2) * Real.exp (2 * Real.exp (1 / ρ ^ 2)) ≤ ‖1 + F w ys‖ := by
      have hprod_ge : E_min * Real.exp (2 * Real.exp (1 / ρ ^ 2)) ≤
          Real.exp (-(Mk (kS s)) ^ 2) *
            Real.exp (Mk (kS s) * Real.exp (1 / (ys - qK (kS s)) ^ 2)) :=
        mul_le_mul (hEmin_le s) hexp_ge (Real.exp_pos _).le (Real.exp_pos _).le
      linarith only [hF_lb, hprod_ge, hCbg_le s]
    rw [hL_def, hcres_def, mul_assoc]
    exact mul_le_mul hpref h1F (mul_nonneg (half_pos hEmin_pos).le (Real.exp_pos _).le)
      (norm_nonneg _)
  have hcross : ∀ e, e ∉ Pstar → (∃ P ∈ Pairings (ZC v), e ∈ P) →
      ‖Kt (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) e.1 e.2‖ ≤ C_cross := by
    intro e heNot ⟨P, hP, heP⟩
    have hPpair : IsPairing (ZC v) P := by
      simpa only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] using hP
    obtain ⟨hlt, h1Z, h2Z⟩ := hPpair.1 e heP
    refine hcross_bnd x hx_le_delta e.1 e.2 hlt fun k hk => ?_
    have hneq := hy0_cross_ne e.1 e.2 hlt h1Z h2Z heNot k hk
    have h2d := hd_sep_le e.1 e.2 k hk hneq
    have h1n := hx_y0_near e.1 h1Z
    have h2n := hx_y0_near e.2 h2Z
    have htri := abs_sub_abs_le_abs_sub (y0 e.1 + y0 e.2 - qK k)
      ((y0 e.1 - spatial (x.ofLp e.1) 0) + (y0 e.2 - spatial (x.ofLp e.2) 0))
    have hsub : (y0 e.1 + y0 e.2 - qK k) -
        ((y0 e.1 - spatial (x.ofLp e.1) 0) + (y0 e.2 - spatial (x.ofLp e.2) 0)) =
        spatial (x.ofLp e.1) 0 + spatial (x.ofLp e.2) 0 - qK k := by ring
    rw [hsub] at htri
    have hadd := abs_add_le (y0 e.1 - spatial (x.ofLp e.1) 0)
      (y0 e.2 - spatial (x.ofLp e.2) 0)
    rw [abs_sub_comm (y0 e.1), abs_sub_comm (y0 e.2)] at hadd
    linarith only [h2d, htri, hadd, h1n, h2n, hρ_d]
  have hdom_res := pairing_sum_dominance hPstar
    (fun e => Kt (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) e.1 e.2)
    hL1 hC_cross1 hdom hstar hcross
  have hprod_L : L_val ^ m ≤
      ∏ e ∈ Pstar, ‖Kt (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) e.1 e.2‖ := by
    have hconst : L_val ^ m = ∏ _e ∈ Pstar, L_val := by rw [Finset.prod_const, hmdef]
    rw [hconst]
    exact Finset.prod_le_prod (fun _ _ => by linarith only [hL1]) hstar
  have hLpow : L_val ^ m = c_res ^ m * Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2)) := by
    rw [hL_def, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hsum_ge : (1 / 2 : ℝ) * c_res ^ m * Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2)) ≤
      ‖∑ P ∈ Pairings (ZC v), ∏ e ∈ P,
        Kt (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) e.1 e.2‖ := by
    linarith only [hdom_res, hprod_L, hLpow]
  have htest_ge : c_test ≤ ‖Hierarchy.tensorTest tests x‖ := htest_bnd x hx_in_delta
  change _ ≤ ‖contC v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
    Hierarchy.tensorTest tests x‖
  unfold contC
  rw [norm_mul, norm_mul, ← hc_NZ_eq]
  have h1 : c_NZ * ((1 / 2 : ℝ) * c_res ^ m * Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2)))
      ≤ c_NZ * ‖∑ P ∈ Pairings (ZC v), ∏ e ∈ P,
        Kt (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) e.1 e.2‖ :=
    mul_le_mul_of_nonneg_left hsum_ge hc_NZ_pos.le
  have h2 := mul_le_mul h1 htest_ge hc_test.le (mul_nonneg hc_NZ_pos.le (norm_nonneg _))
  calc c_NZ * c_test * (1 / 2) * c_res ^ m * Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2))
      = c_NZ * ((1 / 2 : ℝ) * c_res ^ m * Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2))) *
          c_test := by ring
    _ ≤ c_NZ * ‖∑ P ∈ Pairings (ZC v), ∏ e ∈ P,
          Kt (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) e.1 e.2‖ *
          ‖Hierarchy.tensorTest tests x‖ := h2

private theorem TC_boundary_not_integrable_of_r {n m : ℕ} (v : Fin n → TC.Tag)
    (height : Fin n → ℝ) (hheight : StrictMono height)
    (tests : Fin n → YangMills.TestFunction)
    (uStar : Fin n → Spacetime) {δ c_test c_NZ : ℝ}
    (hδpos : 0 < δ) (hc_test : 0 < c_test) (hc_NZ_pos : 0 < c_NZ)
    (hc_NZ_eq : c_NZ = ‖∏ i ∈ NZC v, labelValC (v i)‖)
    (htest_bnd : ∀ x : Points n, (∀ i a, |x.ofLp i a - (uStar i).ofLp a| < δ) →
      c_test ≤ ‖Hierarchy.tensorTest tests x‖)
    (Pstar : Finset (Fin n × Fin n)) (hPstar : Pstar ∈ Pairings (ZC v))
    (hm : 0 < m) (hZ2m : (ZC v).card = 2 * m) (hmdef : m = Pstar.card)
    (eP : Fin m ≃ Pstar)
    (iS jS : Fin m → Fin n) (hiS_eq : ∀ s, iS s = (eP s).1.1) (hjS_eq : ∀ s, jS s = (eP s).1.2)
    (hiS_lt_jS : ∀ s, iS s < jS s)
    (hiS_mem : ∀ s, iS s ∈ ZC v) (hjS_mem : ∀ s, jS s ∈ ZC v)
    (huniq_pair : ∀ s₁ s₂ : Fin m,
      (iS s₁ = iS s₂ ∨ iS s₁ = jS s₂ ∨ jS s₁ = iS s₂ ∨ jS s₁ = jS s₂) → s₁ = s₂)
    (hcover : ∀ i ∈ ZC v, ∃ s : Fin m, i = iS s ∨ i = jS s)
    (hnot_ij : ∀ s₁ s₂ : Fin m, iS s₁ ≠ jS s₂)
    (kS : Fin m → ℕ)
    (hkS_Q : ∀ s, spatial (uStar (iS s)) 0 + spatial (uStar (jS s)) 0 - δ / 4 < qK (kS s) ∧
      qK (kS s) < spatial (uStar (iS s)) 0 + spatial (uStar (jS s)) 0 + δ / 4)
    (τ_i τ_j : Fin m → ℝ) (hτ_diff : ∀ s, |τ_j s - τ_i s| = aK (kS s))
    (hτ_i_near : ∀ s, |τ_i s - time (uStar (iS s))| < δ / 8)
    (hτ_j_near : ∀ s, |τ_j s - time (uStar (jS s))| < δ / 8)
    {r : ℝ} (hrpos : 0 < r)
    (hr_eta : ∀ s : Fin m, r * (height (jS s) - height (iS s)) < etaK (kS s)) :
    ¬ Integrable (fun x : Points n => TC.continuation v (Hierarchy.complexShift r height x)
      (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) := by
  classical
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set xStar : Points n := WithLp.toLp 2 uStar with hxStar_def
  set pairsLt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2) with hpairsLt
  have hpairsLt_ne : pairsLt.Nonempty :=
    ⟨(iS ⟨0, hm⟩, jS ⟨0, hm⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS_lt_jS ⟨0, hm⟩⟩⟩
  set h_min : ℝ := pairsLt.inf' hpairsLt_ne (fun p => height p.2 - height p.1) with hhmin_def
  have hhmin_pos : 0 < h_min := by
    rw [hhmin_def, Finset.lt_inf'_iff]
    intro p hp
    exact sub_pos.mpr (hheight (Finset.mem_filter.mp hp).2)
  set r_min : ℝ := r * h_min with hrmin_def
  have hr_min_pos : 0 < r_min := mul_pos hrpos hhmin_pos
  have hr_im : ∀ i j : Fin n, i < j → r_min ≤ r * (height j - height i) := by
    intro i j hij
    have hle : h_min ≤ height j - height i :=
      Finset.inf'_le (s := pairsLt) (f := fun p : Fin n × Fin n => height p.2 - height p.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
    exact mul_le_mul_of_nonneg_left hle hrpos.le
  obtain ⟨N_r, hNr⟩ := exists_pow_lt_of_lt_one hr_min_pos (by norm_num : (1 / 2 : ℝ) < 1)
  set K1 : ℕ := max N_r (Finset.univ.sup kS) with hK1_def
  have hK1_tail : ∀ k > K1, (2 : ℝ) ^ (-(k : ℤ)) ≤ r_min := by
    intro k hk
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hpow]
    have hkge : N_r ≤ k := le_trans (le_max_left _ _) (le_of_lt hk)
    exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkge) hNr.le
  set forb : Finset ℝ := (Finset.range (K1 + 1)).image qK with hforb_def
  obtain ⟨γ, hγIoo, hγav⟩ := exists_gamma_avoiding m (fun s => spatial (uStar (iS s)) 0)
    hδpos (fun s => qK (kS s)) forb
  let cCenter : Fin n → Axis → ℝ := fun i a =>
    if hi : ∃ s : Fin m, i = iS s then
      if a = (0 : Fin 4) then γ (Classical.choose hi)
      else if a = timeAxis then τ_i (Classical.choose hi)
      else (uStar i).ofLp a
    else if hj : ∃ s : Fin m, i = jS s then
      if a = (0 : Fin 4) then qK (kS (Classical.choose hj)) - γ (Classical.choose hj)
      else if a = timeAxis then τ_j (Classical.choose hj)
      else (uStar i).ofLp a
    else (uStar i).ofLp a
  have hcC_iS0 : ∀ s : Fin m, cCenter (iS s) 0 = γ s := by
    intro s
    have hex : ∃ s' : Fin m, iS s = iS s' := ⟨s, rfl⟩
    have hch : Classical.choose hex = s :=
      huniq_pair _ _ (Or.inl (Classical.choose_spec hex).symm)
    dsimp only [cCenter]
    rw [dif_pos hex, if_pos rfl, hch]
  have hcC_iSt : ∀ s : Fin m, cCenter (iS s) timeAxis = τ_i s := by
    intro s
    have hex : ∃ s' : Fin m, iS s = iS s' := ⟨s, rfl⟩
    have hch : Classical.choose hex = s :=
      huniq_pair _ _ (Or.inl (Classical.choose_spec hex).symm)
    dsimp only [cCenter]
    rw [dif_pos hex, if_neg (by decide : timeAxis ≠ (0 : Fin 4)), if_pos rfl, hch]
  have hcC_jS0 : ∀ s : Fin m, cCenter (jS s) 0 = qK (kS s) - γ s := by
    intro s
    have hnot : ¬ ∃ s' : Fin m, jS s = iS s' := fun ⟨s', hs'⟩ => hnot_ij s' s hs'.symm
    have hex : ∃ s' : Fin m, jS s = jS s' := ⟨s, rfl⟩
    have hch : Classical.choose hex = s :=
      huniq_pair _ _ (Or.inr (Or.inr (Or.inr (Classical.choose_spec hex).symm)))
    dsimp only [cCenter]
    rw [dif_neg hnot, dif_pos hex, if_pos rfl, hch]
  have hcC_jSt : ∀ s : Fin m, cCenter (jS s) timeAxis = τ_j s := by
    intro s
    have hnot : ¬ ∃ s' : Fin m, jS s = iS s' := fun ⟨s', hs'⟩ => hnot_ij s' s hs'.symm
    have hex : ∃ s' : Fin m, jS s = jS s' := ⟨s, rfl⟩
    have hch : Classical.choose hex = s :=
      huniq_pair _ _ (Or.inr (Or.inr (Or.inr (Classical.choose_spec hex).symm)))
    dsimp only [cCenter]
    rw [dif_neg hnot, dif_pos hex, if_neg (by decide : timeAxis ≠ (0 : Fin 4)), if_pos rfl, hch]
  have hcC_near : ∀ (i : Fin n) (a : Axis), |cCenter i a - (uStar i).ofLp a| < δ / 2 := by
    intro i a
    dsimp only [cCenter]
    split_ifs with hi h0 ht hj h0' ht'
    · set s := Classical.choose hi
      have his : i = iS s := Classical.choose_spec hi
      rw [his, h0]
      have hg := hγIoo s
      have hsp : spatial (uStar (iS s)) 0 = (uStar (iS s)).ofLp 0 := rfl
      rw [hsp] at hg
      rw [abs_lt]
      constructor <;> linarith only [hg.1, hg.2, hδpos]
    · set s := Classical.choose hi
      have his : i = iS s := Classical.choose_spec hi
      rw [his, ht]
      exact lt_trans (hτ_i_near s) (by linarith only [hδpos])
    · rw [sub_self, abs_zero]; linarith only [hδpos]
    · set s := Classical.choose hj
      have hjs : i = jS s := Classical.choose_spec hj
      rw [hjs, h0']
      have hg := hγIoo s
      obtain ⟨hQ1, hQ2⟩ := hkS_Q s
      have hsp1 : spatial (uStar (iS s)) 0 = (uStar (iS s)).ofLp 0 := rfl
      have hsp2 : spatial (uStar (jS s)) 0 = (uStar (jS s)).ofLp 0 := rfl
      rw [hsp1, hsp2] at hQ1 hQ2
      rw [hsp1] at hg
      rw [abs_lt]
      constructor <;> linarith only [hg.1, hg.2, hQ1, hQ2, hδpos]
    · set s := Classical.choose hj
      have hjs : i = jS s := Classical.choose_spec hj
      rw [hjs, ht']
      exact lt_trans (hτ_j_near s) (by linarith only [hδpos])
    · rw [sub_self, abs_zero]; linarith only [hδpos]
    · rw [sub_self, abs_zero]; linarith only [hδpos]
  let y0 : Fin n → ℝ := fun i => cCenter i 0
  have hy0_same : ∀ s : Fin m, y0 (iS s) + y0 (jS s) = qK (kS s) := by
    intro s
    dsimp only [y0]
    rw [hcC_iS0 s, hcC_jS0 s]
    ring
  have hy0_cross_ne : ∀ (i j : Fin n), i < j → i ∈ ZC v → j ∈ ZC v → (i, j) ∉ Pstar →
      ∀ k ≤ K1, y0 i + y0 j ≠ qK k := by
    intro i j hij hi hj hnotP k hk
    obtain ⟨s₁, hs₁⟩ := hcover i hi
    obtain ⟨s₂, hs₂⟩ := hcover j hj
    have hsne : s₁ ≠ s₂ := by
      intro hseq
      rw [hseq] at hs₁
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · exact lt_irrefl _ hij
      · have he : (iS s₂, jS s₂) = (eP s₂).1 := Prod.ext (hiS_eq s₂) (hjS_eq s₂)
        rw [he] at hnotP
        exact hnotP (eP s₂).2
      · exact not_lt_of_gt (hiS_lt_jS s₂) hij
      · exact lt_irrefl _ hij
    have hqmem : qK k ∈ forb :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · obtain ⟨h1, h2, h3, h4⟩ := hγav s₁ s₂ hlt (qK k) hqmem
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · simpa only [y0, hcC_iS0] using h1
      · simpa only [y0, hcC_iS0, hcC_jS0] using h2
      · simpa only [y0, hcC_jS0, hcC_iS0] using h3
      · simpa only [y0, hcC_jS0] using h4
    · obtain ⟨h1, h2, h3, h4⟩ := hγav s₂ s₁ hgt (qK k) hqmem
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · simpa only [y0, hcC_iS0, add_comm] using h1
      · simpa only [y0, hcC_iS0, hcC_jS0, add_comm] using h3
      · simpa only [y0, hcC_jS0, hcC_iS0, add_comm] using h2
      · simpa only [y0, hcC_jS0, add_comm] using h4
  set Dset : Finset ℝ :=
    ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ Finset.range (K1 + 1)).image
      (fun p => if y0 p.1.1 + y0 p.1.2 = qK p.2 then (1 : ℝ)
        else |y0 p.1.1 + y0 p.1.2 - qK p.2| / 2) with hDset
  have hDne : Dset.Nonempty := by
    refine ⟨if y0 (iS ⟨0, hm⟩) + y0 (jS ⟨0, hm⟩) = qK 0 then (1 : ℝ)
      else |y0 (iS ⟨0, hm⟩) + y0 (jS ⟨0, hm⟩) - qK 0| / 2, ?_⟩
    exact Finset.mem_image.mpr ⟨((iS ⟨0, hm⟩, jS ⟨0, hm⟩), 0),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.succ_pos K1)⟩, rfl⟩
  set d_sep : ℝ := Dset.min' hDne with hd_sep_def
  have hd_sep_pos : 0 < d_sep := by
    rw [hd_sep_def, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, -, rfl⟩
    split_ifs with heq
    · norm_num
    · exact half_pos (abs_pos.mpr (sub_ne_zero.mpr heq))
  have hd_sep_le : ∀ (i j : Fin n) (k : ℕ), k ≤ K1 → y0 i + y0 j ≠ qK k →
      2 * d_sep ≤ |y0 i + y0 j - qK k| := by
    intro i j k hk hne
    have hmem : |y0 i + y0 j - qK k| / 2 ∈ Dset := by
      refine Finset.mem_image.mpr ⟨((i, j), k),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, ?_⟩
      rw [if_neg hne]
    have hle : d_sep ≤ |y0 i + y0 j - qK k| / 2 := Finset.min'_le Dset _ hmem
    linarith only [hle]
  obtain ⟨c_pref, hc_pref_pos, hpref_bnd⟩ := prefactor_Kt_lower_bound height r xStar hδpos.le
  obtain ⟨C_cross, hC_cross1, hcross_bnd⟩ :=
    norm_Kt_upper_of_sep height r xStar hδpos.le hr_min_pos hd_sep_pos K1 hK1_tail hr_im
  have hres_ex : ∀ s : Fin m, ∃ C_bg : ℝ, 0 ≤ C_bg ∧ ∀ w : ℂ, r_min ≤ w.im →
      w.im < etaK (kS s) → |(|w.re|) - aK (kS s)| < w.im / 4 → ∀ y : ℝ, y ≠ qK (kS s) →
      (∀ k ≤ K1, k ≠ kS s → d_sep ≤ |y - qK k|) →
      Real.exp (-(Mk (kS s)) ^ 2) *
        Real.exp (Mk (kS s) * Real.exp (1 / (y - qK (kS s)) ^ 2)) - C_bg ≤ ‖1 + F w y‖ :=
    fun s => norm_one_add_F_resonant_lower (kS s) K1 hr_min_pos hd_sep_pos hK1_tail
  choose C_bg hC_bg0 hC_bg_bnd using hres_ex
  set C_bg_max : ℝ := Finset.univ.sup' hne_m C_bg with hCbgmax_def
  have hCbgmax_ge : ∀ s : Fin m, C_bg s ≤ C_bg_max := fun s =>
    Finset.le_sup' C_bg (Finset.mem_univ s)
  have hCbgmax0 : 0 ≤ C_bg_max := le_trans (hC_bg0 ⟨0, hm⟩) (hCbgmax_ge ⟨0, hm⟩)
  set E_min : ℝ := Finset.univ.inf' hne_m (fun s => Real.exp (-(Mk (kS s)) ^ 2)) with hEmin_def
  have hEmin_pos : 0 < E_min := by
    rw [hEmin_def, Finset.lt_inf'_iff]
    intro s _
    exact Real.exp_pos _
  have hEmin_le : ∀ s : Fin m, E_min ≤ Real.exp (-(Mk (kS s)) ^ 2) := fun s =>
    Finset.inf'_le (fun s' => Real.exp (-(Mk (kS s')) ^ 2)) (Finset.mem_univ s)
  set c_res : ℝ := c_pref * (E_min / 2) with hcres_def
  have hcres_pos : 0 < c_res := mul_pos hc_pref_pos (half_pos hEmin_pos)
  set w_c : ℝ := min (δ / 4) (r_min / 8) with hwc_def
  have hwc_pos : 0 < w_c := lt_min (by linarith only [hδpos]) (by linarith only [hr_min_pos])
  set B_req : ℝ := max (2 * C_bg_max / E_min)
    (max 1 (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res) + 1 with hBreq_def
  have hBreq_pos : 0 < B_req := by
    have h1 : 0 ≤ 2 * C_bg_max / E_min := by positivity
    linarith only [h1, hBreq_def, le_max_left (2 * C_bg_max / E_min)
      (max 1 (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res)]
  set ρ_max : ℝ := min (min (δ / 4) (d_sep / 2)) (1 / Real.sqrt B_req) with hρmax_def
  have hρmax_pos : 0 < ρ_max := lt_min (lt_min (by linarith only [hδpos]) (by linarith only [hd_sep_pos]))
    (div_pos zero_lt_one (Real.sqrt_pos.mpr hBreq_pos))
  set c_g : ℝ := c_NZ * c_test * (1 / 2) * c_res ^ m with hcg_def
  have hcg_pos : 0 < c_g := by positivity
  set c_vol : ℝ := w_c ^ (4 * n - 2 * m) with hcvol_def
  have hcvol_pos : 0 < c_vol := pow_pos hwc_pos _
  set c_const : ℝ := c_g * c_vol with hcconst_def
  have hcconst_pos : 0 < c_const := mul_pos hcg_pos hcvol_pos
  apply not_integrable_of_box_blowup
  intro M
  obtain ⟨ρ, hρpos, hρlt, hM_ineq⟩ := exists_small_rho_blowup hm hcconst_pos hρmax_pos (M := M)
  have hρ_δ : ρ < δ / 4 := lt_of_lt_of_le hρlt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hρ_d : ρ < d_sep / 2 := lt_of_lt_of_le hρlt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hρ_B : ρ < 1 / Real.sqrt B_req := lt_of_lt_of_le hρlt (min_le_right _ _)
  have hB_lt_exp : B_req < Real.exp (2 * Real.exp (1 / ρ ^ 2)) := by
    have hsq : ρ ^ 2 < 1 / B_req := by
      have h1 : ρ ^ 2 < (1 / Real.sqrt B_req) ^ 2 :=
        sq_lt_sq' (by linarith only [hρpos, div_pos zero_lt_one (Real.sqrt_pos.mpr hBreq_pos)]) hρ_B
      rw [div_pow, one_pow, Real.sq_sqrt hBreq_pos.le] at h1
      exact h1
    have hinv : B_req < 1 / ρ ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hρpos 2)]
      have h1 := (lt_div_iff₀ hBreq_pos).mp hsq
      linarith only [h1]
    have he1 : 1 / ρ ^ 2 ≤ Real.exp (1 / ρ ^ 2) := by
      linarith only [Real.add_one_le_exp (1 / ρ ^ 2)]
    have he2 : 2 * Real.exp (1 / ρ ^ 2) ≤ Real.exp (2 * Real.exp (1 / ρ ^ 2)) := by
      linarith only [Real.add_one_le_exp (2 * Real.exp (1 / ρ ^ 2))]
    linarith only [hinv, he1, he2, Real.exp_pos (1 / ρ ^ 2)]
  let c0 : Fin n → Axis → ℝ := fun i a =>
    if hi : ∃ s : Fin m, i = iS s then
      if a = (0 : Fin 4) then γ (Classical.choose hi) - ρ / 8
      else cCenter i a - w_c / 2
    else if hj : ∃ s : Fin m, i = jS s then
      if a = (0 : Fin 4) then qK (kS (Classical.choose hj)) - γ (Classical.choose hj) + 5 * ρ / 8
      else cCenter i a - w_c / 2
    else cCenter i a - w_c / 2
  let hiBox : Fin n → Axis → ℝ := fun i a =>
    c0 i a + (if i ∈ ZC v ∧ a = (0 : Fin 4) then ρ / 4 else w_c)
  set U : Set (Points n) := coordBox c0 hiBox with hU_def
  set L_val : ℝ := c_res * Real.exp (2 * Real.exp (1 / ρ ^ 2)) with hL_def
  set c_val : ℝ := c_g * Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2)) with hcval_def
  have hL1 : 1 ≤ L_val := by
    have hmax : max 1 (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res ≤ B_req - 1 := by
      linarith only [hBreq_def, le_max_right (2 * C_bg_max / E_min)
        (max 1 (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res)]
    have hdiv : 1 / c_res ≤ max 1 (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res :=
      div_le_div_of_nonneg_right (le_max_left _ _) hcres_pos.le
    have h2 : 1 / c_res < Real.exp (2 * Real.exp (1 / ρ ^ 2)) := by
      linarith only [hmax, hdiv, hB_lt_exp]
    have h3 := (div_lt_iff₀ hcres_pos).mp h2
    linarith only [hL_def, h3]
  have hdom : 2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ Pstar.card ≤ L_val := by
    have hmax : max 1 (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res ≤ B_req - 1 := by
      linarith only [hBreq_def, le_max_right (2 * C_bg_max / E_min)
        (max 1 (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res)]
    have hdiv : (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res ≤
        max 1 (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res :=
      div_le_div_of_nonneg_right (le_max_right _ _) hcres_pos.le
    have h2 : (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res
        < Real.exp (2 * Real.exp (1 / ρ ^ 2)) := by
      linarith only [hmax, hdiv, hB_lt_exp]
    have h3 := (div_lt_iff₀ hcres_pos).mp h2
    rw [hL_def, ← hmdef]
    linarith only [h3]
  have hCbg_le : ∀ s : Fin m, C_bg s ≤ (E_min / 2) * Real.exp (2 * Real.exp (1 / ρ ^ 2)) := by
    intro s
    have hle : 2 * C_bg_max / E_min ≤ B_req := by
      linarith only [hBreq_def, le_max_left (2 * C_bg_max / E_min)
        (max 1 (2 * ((Pairings (ZC v)).card : ℝ) * C_cross ^ m) / c_res)]
    have h1 : 2 * C_bg_max / E_min < Real.exp (2 * Real.exp (1 / ρ ^ 2)) :=
      lt_of_le_of_lt hle hB_lt_exp
    have h2 := (div_lt_iff₀ hEmin_pos).mp h1
    linarith only [h2, hCbgmax_ge s]
  refine ⟨U, measurableSet_coordBox c0 hiBox, c_val, by positivity, ?_, ?_⟩
  · intro x hx
    have hx_iS0 : ∀ s : Fin m, γ s - ρ / 8 < x.ofLp (iS s) 0 ∧ x.ofLp (iS s) 0 < γ s + ρ / 8 := by
      intro s
      have hmem := hx (iS s) 0
      have hch : Classical.choose (⟨s, rfl⟩ : ∃ s', iS s = iS s') = s :=
        huniq_pair _ _ (Or.inl (Classical.choose_spec (⟨s, rfl⟩ : ∃ s', iS s = iS s')).symm)
      have hlo : c0 (iS s) 0 = γ s - ρ / 8 := by
        dsimp only [c0]; rw [dif_pos ⟨s, rfl⟩, if_pos rfl, hch]
      have hhi : hiBox (iS s) 0 = γ s + ρ / 8 := by
        dsimp only [hiBox]; rw [hlo, if_pos ⟨hiS_mem s, rfl⟩]; ring
      exact ⟨by linarith only [hmem.1, hlo], by linarith only [hmem.2, hhi]⟩
    have hx_jS0 : ∀ s : Fin m, qK (kS s) - γ s + 5 * ρ / 8 < x.ofLp (jS s) 0 ∧
        x.ofLp (jS s) 0 < qK (kS s) - γ s + 7 * ρ / 8 := by
      intro s
      have hmem := hx (jS s) 0
      have hnot : ¬ ∃ s' : Fin m, jS s = iS s' := fun ⟨s', hs'⟩ => hnot_ij s' s hs'.symm
      have hch : Classical.choose (⟨s, rfl⟩ : ∃ s', jS s = jS s') = s :=
        huniq_pair _ _ (Or.inr (Or.inr (Or.inr
          (Classical.choose_spec (⟨s, rfl⟩ : ∃ s', jS s = jS s')).symm)))
      have hlo : c0 (jS s) 0 = qK (kS s) - γ s + 5 * ρ / 8 := by
        dsimp only [c0]; rw [dif_neg hnot, dif_pos ⟨s, rfl⟩, if_pos rfl, hch]
      have hhi : hiBox (jS s) 0 = qK (kS s) - γ s + 7 * ρ / 8 := by
        dsimp only [hiBox]; rw [hlo, if_pos ⟨hjS_mem s, rfl⟩]; ring
      exact ⟨by linarith only [hmem.1, hlo], by linarith only [hmem.2, hhi]⟩
    have hx_other0 : ∀ i : Fin n, i ∉ ZC v →
        cCenter i 0 - w_c / 2 < x.ofLp i 0 ∧ x.ofLp i 0 < cCenter i 0 + w_c / 2 := by
      intro i hiZ
      have hmem := hx i 0
      have hni : ¬ ∃ s : Fin m, i = iS s := fun ⟨s, hs⟩ => hiZ (hs ▸ hiS_mem s)
      have hnj : ¬ ∃ s : Fin m, i = jS s := fun ⟨s, hs⟩ => hiZ (hs ▸ hjS_mem s)
      have hlo : c0 i 0 = cCenter i 0 - w_c / 2 := by
        dsimp only [c0]; rw [dif_neg hni, dif_neg hnj]
      have hhi : hiBox i 0 = cCenter i 0 + w_c / 2 := by
        dsimp only [hiBox]; rw [hlo, if_neg (fun h => hiZ h.1)]; ring
      exact ⟨by linarith only [hmem.1, hlo], by linarith only [hmem.2, hhi]⟩
    have hx_other : ∀ (i : Fin n) (a : Axis), a ≠ (0 : Fin 4) →
        cCenter i a - w_c / 2 < x.ofLp i a ∧ x.ofLp i a < cCenter i a + w_c / 2 := by
      intro i a ha0
      have hmem := hx i a
      have hlo : c0 i a = cCenter i a - w_c / 2 := by
        dsimp only [c0]; split_ifs <;> first | contradiction | rfl
      have hhi : hiBox i a = cCenter i a + w_c / 2 := by
        dsimp only [hiBox]; rw [hlo, if_neg (fun h => ha0 h.2)]; ring
      exact ⟨by linarith only [hmem.1, hlo], by linarith only [hmem.2, hhi]⟩
    have hx_iSt : ∀ s : Fin m, τ_i s - w_c / 2 < x.ofLp (iS s) timeAxis ∧
        x.ofLp (iS s) timeAxis < τ_i s + w_c / 2 := by
      intro s
      have h := hx_other (iS s) timeAxis (by decide)
      rwa [hcC_iSt s] at h
    have hx_jSt : ∀ s : Fin m, τ_j s - w_c / 2 < x.ofLp (jS s) timeAxis ∧
        x.ofLp (jS s) timeAxis < τ_j s + w_c / 2 := by
      intro s
      have h := hx_other (jS s) timeAxis (by decide)
      rwa [hcC_jSt s] at h
    rw [hcval_def, hcg_def]
    exact TC_boundary_box_pointwise_lower v height tests uStar xStar (fun _ _ => rfl)
      hδpos hc_test hc_NZ_pos hc_NZ_eq hcres_def (min_le_left _ _) (min_le_right _ _)
      hρpos hρ_δ hρ_d hL_def hL1 hC_cross1 hEmin_pos Pstar hPstar hmdef hdom eP
      iS jS hiS_eq hjS_eq hiS_lt_jS hcover kS K1 τ_i τ_j hτ_diff γ
      cCenter hcC_iS0 hcC_jS0 hcC_near y0 (fun _ => rfl) hy0_same hy0_cross_ne hd_sep_le
      hr_im hr_eta htest_bnd hpref_bnd hcross_bnd C_bg hC_bg_bnd hEmin_le hCbg_le
      x hx_iS0 hx_jS0 hx_other0 hx_iSt hx_jSt hx_other
  · have hvol : volume U = ENNReal.ofReal (c_vol * (ρ / 4) ^ (2 * m)) := by
      rw [hU_def, volume_hybrid_box (ZC v) c0 hρpos hwc_pos, hZ2m, hcvol_def]
    rw [hvol, ← ENNReal.ofReal_mul (by positivity : 0 ≤ c_val)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hcconst_def] at hM_ineq
    rw [hcval_def]
    have hmul : c_g * Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2)) *
        (c_vol * (ρ / 4) ^ (2 * m)) =
        c_g * c_vol * (ρ / 4) ^ (2 * m) *
        Real.exp ((2 * (m : ℝ)) * Real.exp (1 / ρ ^ 2)) := by ring
    linarith only [hM_ineq, hmul]

private theorem TC_boundary_case_even_pos {n : ℕ} (v : Fin n → TC.Tag)
    (hpos : 0 < (ZC v).card) (heven : (ZC v).card % 2 = 0)
    (height : Fin n → ℝ) (hheight : StrictMono height)
    (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, TC.continuation v (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x)
      (𝓝[>] 0) (𝓝 (TC.theory.fields.vacuumExpectation (fun i => TC.toLabel (v i).1 (v i).2) tests)) := by
  classical
  have hneZ : (ZC v).Nonempty := Finset.card_pos.mp hpos
  rw [vacuumExpectation_TC_eq_zero_of_nonempty hneZ tests]
  by_cases hzero : ∃ i : Fin n, ∀ u : Spacetime, tests i u = 0
  · obtain ⟨i0, hi0⟩ := hzero
    have hfun : ∀ r x, TC.continuation v (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x = 0 := fun r x => by
      rw [Hierarchy.tensorTest, Finset.prod_eq_zero (Finset.mem_univ i0) (hi0 _), mul_zero]
    simp_rw [hfun, integral_zero]
    exact tendsto_const_nhds
  push Not at hzero
  choose uStar huStar using hzero
  obtain ⟨δ, c_test, hδpos, _, hc_test, htest_bnd⟩ := tensorTest_box_lower tests uStar huStar
  set c_NZ : ℝ := ‖∏ i ∈ NZC v, labelValC (v i)‖ with hc_NZ_def
  have hc_NZ_pos : 0 < c_NZ := by
    rw [hc_NZ_def, norm_pos_iff]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨Pstar, hPstar⟩ := exists_pairing_of_even_card (ZC v) heven
  have hPstar_pair : IsPairing (ZC v) Pstar := by
    simpa only [Pairings, Finset.mem_filter, Finset.mem_univ, true_and] using hPstar
  have hZcard : (ZC v).card = Pstar.card * 2 := card_eq_mul_two_of_isPairing hPstar_pair
  set m : ℕ := Pstar.card with hmdef
  have hm : 0 < m := by omega
  have hZ2m : (ZC v).card = 2 * m := by omega
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let eP : Fin m ≃ Pstar := (Fintype.equivFinOfCardEq (Fintype.card_coe Pstar)).symm
  let iS : Fin m → Fin n := fun s => (eP s).1.1
  let jS : Fin m → Fin n := fun s => (eP s).1.2
  have hiS_lt_jS : ∀ s : Fin m, iS s < jS s := fun s => (hPstar_pair.1 (eP s).1 (eP s).2).1
  have hiS_mem : ∀ s : Fin m, iS s ∈ ZC v := fun s => (hPstar_pair.1 (eP s).1 (eP s).2).2.1
  have hjS_mem : ∀ s : Fin m, jS s ∈ ZC v := fun s => (hPstar_pair.1 (eP s).1 (eP s).2).2.2
  have huniq_pair : ∀ s₁ s₂ : Fin m,
      (iS s₁ = iS s₂ ∨ iS s₁ = jS s₂ ∨ jS s₁ = iS s₂ ∨ jS s₁ = jS s₂) → s₁ = s₂ := by
    intro s₁ s₂ h
    have heq_e : (eP s₁).1 = (eP s₂).1 := by
      rcases h with h | h | h | h
      · obtain ⟨e, -, huniq⟩ := hPstar_pair.2 (iS s₁) (hiS_mem s₁)
        exact (huniq _ ⟨(eP s₁).2, Or.inl rfl⟩).trans (huniq _ ⟨(eP s₂).2, Or.inl h.symm⟩).symm
      · obtain ⟨e, -, huniq⟩ := hPstar_pair.2 (iS s₁) (hiS_mem s₁)
        exact (huniq _ ⟨(eP s₁).2, Or.inl rfl⟩).trans (huniq _ ⟨(eP s₂).2, Or.inr h.symm⟩).symm
      · obtain ⟨e, -, huniq⟩ := hPstar_pair.2 (jS s₁) (hjS_mem s₁)
        exact (huniq _ ⟨(eP s₁).2, Or.inr rfl⟩).trans (huniq _ ⟨(eP s₂).2, Or.inl h.symm⟩).symm
      · obtain ⟨e, -, huniq⟩ := hPstar_pair.2 (jS s₁) (hjS_mem s₁)
        exact (huniq _ ⟨(eP s₁).2, Or.inr rfl⟩).trans (huniq _ ⟨(eP s₂).2, Or.inr h.symm⟩).symm
    exact eP.injective (Subtype.ext heq_e)
  have hcover : ∀ i ∈ ZC v, ∃ s : Fin m, i = iS s ∨ i = jS s := by
    intro i hi
    obtain ⟨e, ⟨heP, hinc⟩, -⟩ := hPstar_pair.2 i hi
    refine ⟨eP.symm ⟨e, heP⟩, ?_⟩
    have hval : (eP (eP.symm ⟨e, heP⟩)).1 = e := by simp
    rcases hinc with h | h
    · left; simpa [iS, hval] using h.symm
    · right; simpa [jS, hval] using h.symm
  have hnot_ij : ∀ s₁ s₂ : Fin m, iS s₁ ≠ jS s₂ := by
    intro s₁ s₂ h
    have hs : s₁ = s₂ := huniq_pair s₁ s₂ (Or.inr (Or.inl h))
    rw [hs] at h
    exact (ne_of_lt (hiS_lt_jS s₂)) h
  let t0 : Fin m → ℝ := fun s => time (uStar (jS s)) - time (uStar (iS s))
  let q0 : Fin m → ℝ := fun s => spatial (uStar (iS s)) 0 + spatial (uStar (jS s)) 0
  obtain ⟨kS, _, hkS_box⟩ := exists_distinct_aK_qK
    (fun s => |t0 s| + δ / 8) (fun s => |t0 s| + δ / 4)
    (fun s => q0 s - δ / 4) (fun s => q0 s + δ / 4)
    (fun s => by linarith only [abs_nonneg (t0 s), hδpos])
    (fun s => by linarith only [hδpos])
    (fun s => by linarith only [hδpos])
  let τ_i : Fin m → ℝ := fun s =>
    if 0 ≤ t0 s then time (uStar (iS s)) - (aK (kS s) - t0 s) / 2
    else time (uStar (iS s)) + (aK (kS s) + t0 s) / 2
  let τ_j : Fin m → ℝ := fun s =>
    if 0 ≤ t0 s then time (uStar (jS s)) + (aK (kS s) - t0 s) / 2
    else time (uStar (jS s)) - (aK (kS s) + t0 s) / 2
  have hτ_diff : ∀ s : Fin m, |τ_j s - τ_i s| = aK (kS s) := by
    intro s
    have ha := aK_pos (kS s)
    dsimp only [τ_i, τ_j]
    split_ifs with ht
    · have heq : time (uStar (jS s)) + (aK (kS s) - t0 s) / 2 -
          (time (uStar (iS s)) - (aK (kS s) - t0 s) / 2) = aK (kS s) := by
        dsimp only [t0]; ring
      rw [heq, abs_of_pos ha]
    · have heq : time (uStar (jS s)) - (aK (kS s) + t0 s) / 2 -
          (time (uStar (iS s)) + (aK (kS s) + t0 s) / 2) = -(aK (kS s)) := by
        dsimp only [t0]; ring
      rw [heq, abs_neg, abs_of_pos ha]
  have hτ_i_near : ∀ s : Fin m, |τ_i s - time (uStar (iS s))| < δ / 8 := by
    intro s
    obtain ⟨hA1, hA2, -, -⟩ := hkS_box s
    dsimp only [τ_i]
    split_ifs with ht
    · rw [abs_of_nonneg ht] at hA1 hA2
      have heq : time (uStar (iS s)) - (aK (kS s) - t0 s) / 2 - time (uStar (iS s))
          = -((aK (kS s) - t0 s) / 2) := by ring
      rw [heq, abs_neg, abs_of_pos (by linarith only [hA1, hδpos])]
      linarith only [hA2]
    · push Not at ht
      rw [abs_of_neg ht] at hA1 hA2
      have heq : time (uStar (iS s)) + (aK (kS s) + t0 s) / 2 - time (uStar (iS s))
          = (aK (kS s) + t0 s) / 2 := by ring
      rw [heq, abs_of_pos (by linarith only [hA1, hδpos])]
      linarith only [hA2]
  have hτ_j_near : ∀ s : Fin m, |τ_j s - time (uStar (jS s))| < δ / 8 := by
    intro s
    obtain ⟨hA1, hA2, -, -⟩ := hkS_box s
    dsimp only [τ_j]
    split_ifs with ht
    · rw [abs_of_nonneg ht] at hA1 hA2
      have heq : time (uStar (jS s)) + (aK (kS s) - t0 s) / 2 - time (uStar (jS s))
          = (aK (kS s) - t0 s) / 2 := by ring
      rw [heq, abs_of_pos (by linarith only [hA1, hδpos])]
      linarith only [hA2]
    · push Not at ht
      rw [abs_of_neg ht] at hA1 hA2
      have heq : time (uStar (jS s)) - (aK (kS s) + t0 s) / 2 - time (uStar (jS s))
          = -((aK (kS s) + t0 s) / 2) := by ring
      rw [heq, abs_neg, abs_of_pos (by linarith only [hA1, hδpos])]
      linarith only [hA2]
  set r0 : ℝ := Finset.univ.inf' hne_m
    (fun s => etaK (kS s) / (height (jS s) - height (iS s))) with hr0def
  have hr0_pos : 0 < r0 := by
    rw [hr0def, Finset.lt_inf'_iff]
    intro s _
    exact div_pos (etaK_pos (kS s)) (sub_pos.mpr (hheight (hiS_lt_jS s)))
  have hnotint : ∀ r ∈ Set.Ioo (0 : ℝ) r0,
      ¬ Integrable (fun x : Points n => TC.continuation v (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) := by
    intro r ⟨hrpos, hrr0⟩
    have hr_eta : ∀ s : Fin m, r * (height (jS s) - height (iS s)) < etaK (kS s) := by
      intro s
      have hle : r0 ≤ etaK (kS s) / (height (jS s) - height (iS s)) :=
        Finset.inf'_le (fun s' => etaK (kS s') / (height (jS s') - height (iS s')))
          (Finset.mem_univ s)
      have hlt : r < etaK (kS s) / (height (jS s) - height (iS s)) := lt_of_lt_of_le hrr0 hle
      exact (lt_div_iff₀ (sub_pos.mpr (hheight (hiS_lt_jS s)))).mp hlt
    exact TC_boundary_not_integrable_of_r v height hheight tests uStar
      hδpos hc_test hc_NZ_pos hc_NZ_def htest_bnd Pstar hPstar hm hZ2m hmdef eP
      iS jS (fun _ => rfl) (fun _ => rfl) hiS_lt_jS hiS_mem hjS_mem huniq_pair hcover hnot_ij
      kS (fun s => ⟨(hkS_box s).2.2.1, (hkS_box s).2.2.2⟩) τ_i τ_j hτ_diff hτ_i_near hτ_j_near
      hrpos hr_eta
  have hev : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝[>] 0]
      (fun r => ∫ x : Points n, TC.continuation v (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hr0_pos) fun r hr =>
      (MeasureTheory.integral_undef (hnotint r hr)).symm
  exact tendsto_const_nhds.congr' hev

private theorem TC_boundary {n : ℕ} (v : Fin n → TC.Tag) (height : Fin n → ℝ)
    (hheight : StrictMono height) (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, TC.continuation v (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x)
      (𝓝[>] 0) (𝓝 (TC.theory.fields.vacuumExpectation (fun i => TC.toLabel (v i).1 (v i).2) tests)) := by
  by_cases h0 : (ZC v).card = 0
  · exact TC_boundary_case_empty v (Finset.card_eq_zero.mp h0) height tests
  · by_cases hodd : (ZC v).card % 2 = 1
    · exact TC_boundary_case_odd v hodd height tests
    · exact TC_boundary_case_even_pos v (Nat.pos_of_ne_zero h0) (by omega) height hheight tests

private theorem TC_reconstructed : TC.Reconstructed where
  axioms := theoryC_axioms
  faithful := theoryC_faithful
  injective := toLabelFun_injective
  acts := theoryC_acts
  covers := toLabelFun_covers
  represents := projectC_surjective
  normalized := TC_normalized
  fullSupport := TC_fullSupport
  permutation := TC_permutation
  smooth := TC_smooth
  characterContinuity := TC_characterContinuity
  mixture := TC_mixture
  analytic := TC_analytic
  root := TC_root
  boundary := fun v height hheight tests => TC_boundary v height hheight tests

end

theorem MassGap.Outside.L_stmt_0103 :
    ¬(∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C),
      T.Reconstructed → (HasMassGap T.theory ↔ HasClusteringGap T)) := by
  intro h
  have hiff := h gTriv CTriv TC TC_reconstructed
  exact theoryC_not_hasMassGap (hiff.mpr TC_hasClusteringGap)


