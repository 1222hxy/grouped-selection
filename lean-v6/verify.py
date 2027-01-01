# Python 3, elan and Git required. Run from the unzipped source directory.
from pathlib import Path
import subprocess, os, sys
base = Path(__file__).resolve().parent
repo = base/'mathlib-v4.33.0'
env = dict(os.environ)
if hasattr(sys.stdout, 'reconfigure'): sys.stdout.reconfigure(encoding='utf-8')
if not repo.exists():
    subprocess.run(['git','clone','--depth','1','--branch','v4.33.0',
                    'https://github.com/leanprover-community/mathlib4.git',str(repo)],check=True)
def run(args):
    return subprocess.check_output(args, cwd=repo, env=env, encoding='utf-8').strip()
assert run(['git','rev-parse','HEAD']) == 'db584cd6d46c92f209a44c0f1c829460d327499d'
modules=['Mathlib.Analysis.Real.Sqrt','Mathlib.Topology.Instances.Real.Lemmas','Mathlib.Algebra.Order.Archimedean.Real.Basic','Mathlib.Algebra.BigOperators.Ring.Finset','Mathlib.Data.Real.Basic','Mathlib.Tactic.NormNum','Mathlib.Tactic.Ring','Mathlib.Tactic.Linarith','Mathlib.Tactic.FieldSimp','Mathlib.Tactic.Positivity','Mathlib.Tactic.GCongr','Mathlib.Algebra.Order.BigOperators.Group.Finset','Mathlib.Data.Fintype.BigOperators']
modules+=['Mathlib.Topology.Sequences','Mathlib.Topology.Order.Compact','Mathlib.Topology.Algebra.Order.Field','Mathlib.Topology.Instances.Real.Lemmas','Mathlib.Tactic.FinCases','Mathlib.Tactic.IntervalCases']
modules=[m for m in modules if (repo/Path(*m.split('.')).with_suffix('.lean')).is_file()]
subprocess.run(['lake','exe','cache','get',*modules],cwd=repo,env=env,check=True)
names = ['Base', 'EightGroups', 'Asymptotics', 'Minimax', 'Second', 'Witness', 'IntegerPlan', 'SharpExample', 'Strict', 'Bands', 'StrongPlan', 'UniquePeak', 'Uniqueness', 'Stable', 'Localization', 'RoundingLimit', 'GlobalSecond', 'Reserved', 'Price', 'Uniform', 'Joint', 'WeightedRows', 'PairLaw', 'ScalarGap', 'ScalarUpper', 'BinaryRows', 'ScalarExact', 'LeveragePair', 'FloorTransfer', 'Models', 'LowerRows', 'LowerLimit', 'Repeated', 'Central', 'TailGap', 'TailStats', 'CompleteSubset', 'Profiles', 'Modes', 'ProfileLimit', 'CompactProfiles', 'Barrier', 'Distinct', 'Regression', 'Avoid', 'Realize', 'ScalarRegression', 'RawLines', 'Omission', 'Directions', 'RegressionLimit']
roots = [base, base.parent/"v5",base.parent/"v4"]
sources = {n: next((root/(n+".lean")).read_text("utf8") for root in roots if (root/(n+".lean")).is_file()) for n in names}
if not __debug__: raise RuntimeError('Run Python without -O')
assert run(['git','rev-parse','HEAD'])=='db584cd6d46c92f209a44c0f1c829460d327499d'
import time, hashlib, re
checks = {'Base': ['common_maximum', 'four_common_maximum', 'symmetric_minimum', 'two_plans', 'four_minimum', 'full_data_minimum', 'frequency_spec', 'finite_lower', 'finite_strict', 'four_exact_plan', 'four_finite_exact', 'certificate_sound', 'round_bonus', 'quadratic_price', 'first_plan', 'round_linear', 'tangent', 'round_plan', 'period_formula', 'parameters', 'selection_plan', 'choose_one', 'different_upper', 'general_maximum', 'nearest_nat', 'fill_budget', 'full_upper', 'full_maximum', 'closest_integer', 'g_min', 'paper_upper', 'paper_maximum', 'one_maximum', 'sse_identity', 'two_label_bound', 'reduce_labels', 'grid_count', 'raw_group_grid', 'raw_grid_upper'], 'EightGroups': ['secant', 'round_two', 'lottery', 'band', 'narrow', 'mid_parameters', 'erased_slack', 'eight_last', 'second_plan', 'middle_plan', 'different_eight', 'general_eight', 'full_eight', 'paper_eight', 'paper_max_eight'], 'Asymptotics': ['g_increase', 'bounded_price', 'high_price', 'make_counts', 'grid_transfer', 'best_predictor', 'raw_lower', 'raw_estimate', 'upper_eventually', 'raw_row', 'raw_approx', 'lower_eventually', 'limit_all', 'limit_eight', 'limit_one'], 'Minimax': ['supInf_eq', 'continuous_supInf', 'data_supInf', 'minimax_limit', 'main_theorem'], 'Second': ['freq_lt', 'balance', 'coeff_eight', 'strict_few', 'strict_branch', 'absorb_gap', 'all_branches', 'active_count', 'discrete_support', 'shifted_lower', 'shifted_ratio'], 'Witness': ['rational_freq', 'rational_size', 'covered_witness', 'raw_second_lower', 'curve_limit', 'second_lower', 'candidate_bounds', 'candidate_le_freq', 'uniform_lower_mem'], 'IntegerPlan': ['round_active'], 'SharpExample': ['integer_remainder', 'sharp_plan', 'sample_sandwich', 'ratio_one', 'sample_limit'], 'Strict': ['strict_secant', 'strict_pick_order', 'strict_pick', 'strong_lottery'], 'Bands': ['strict_slack', 'strict_erased', 'weak_narrow', 'all_band'], 'StrongPlan': ['strict_fixed', 'strict_eight_last', 'strict_second', 'strict_middle'], 'UniquePeak': ['strict_step', 'strict_interp', 'strict_find'], 'Uniqueness': ['extreme_positive', 'extreme_flat', 'extreme_freq', 'extreme_unique'], 'Stable': ['plain_plan', 'subset_plan', 'symmetric_card', 'freq_interior', 'stable_choice'], 'Localization': ['zero_test', 'coordinate_test', 'choose_late', 'bounded_over_large', 'test_positive', 'positive_to_extreme', 'localize_grid'], 'RoundingLimit': ['active_estimate', 'passive_estimate', 'small_times_bounded', 'base_sum', 'share_sum', 'offset_sum', 'round_local', 'residual_limit', 'aggregate_estimate'], 'GlobalSecond': ['tied_price', 'fixed_branch', 'frequent_choice', 'grid_second_bound', 'second_upper', 'second_order', 'second_order_eight'], 'Reserved': ['reserved_plan', 'reserved_budget', 'full_reserved', 'round_full'], 'Price': ['safe_between', 'safe_spare', 'safe_reserved'], 'Uniform': ['safe_round', 'low_round', 'high_round', 'uniform_grid', 'rate_arithmetic', 'uniform_upper', 'uniform_remainder'], 'Joint': ['candidate_envelope', 'joint_bounds', 'joint_limit', 'correction_not_periodic'], 'WeightedRows': ['mr_pos', 'mr_gap', 'two_size', 'two_dot', 'linear_pair', 'balanced_pair'], 'PairLaw': ['pair_avg', 'pair_law'], 'ScalarGap': ['tangent_U', 'support_U', 'gap_half', 'gap_select', 'first_right', 'slot_heavyFrac', 'slot_interior', 'heavyFrac_mono', 'scalar_gap'], 'ScalarUpper': ['scalar_param', 'support_range', 'scalar_upper'], 'BinaryRows': ['count_pair', 'sum_pair', 'binary_rows'], 'ScalarExact': ['rational_above', 'risk_cont', 'first_midpoint', 'scalar_sandwich', 'scalar_exact'], 'LeveragePair': ['pair_identity', 'grid_witness', 'pair_multiplier', 'leverage_pair'], 'FloorTransfer': ['floor_transfer'], 'Models': ['pick_repeat', 'pick_subset', 'pick_all'], 'LowerRows': ['effective_freq', 'risk_lower', 'lower_rows'], 'LowerLimit': ['line_witness', 'asymptotic_join', 'common_lower', 'free_lower'], 'Repeated': ['continuum_pos', 'pick_margin', 'small_linear', 'repeat_upper', 'leverage_limit'], 'Central': ['center_improve', 'central_round', 'complete_center'], 'TailGap': ['sum_net', 'tail_nearest', 'tail_atom'], 'TailStats': ['make_stats', 'Stats.cp', 'Stats.bp', 'Stats.tb', 'Stats.ss_le', 'Stats.pl', 'Stats.large', 'Stats.db', 'Stats.tail_small'], 'CompleteSubset': ['stats_center', 'Stats.prepare', 'Stats.complete'], 'Profiles': ['Offers.mono', 'Offers.use', 'zero_offer', 'profile_exists'], 'Modes': ['mode_spare', 'mode_trim', 'make_modes', 'charge_limit', 'positive_modes'], 'ProfileLimit': ['nonneg_charge', 'penalty_limit', 'offer_capped', 'scalar_profile_limit'], 'CompactProfiles': ['round_proportions', 'compact_profiles'], 'Barrier': ['Barrier.test', 'barrier_limit'], 'Distinct': ['subset_upper', 'distinct_limit', 'at_most_limit', 'prescribed_limit'], 'Regression': ['Block.make_block', 'Block.excess', 'Block.training', 'Block.ep', 'Block.normalize'], 'Avoid': ['avoid_bad'], 'Realize': ['Rows.raw_energy', 'Rows.raw_mass', 'Rows.raw_fit'], 'ScalarRegression': ['counted_positive', 'scalar_regression_exact'], 'RawLines': ['raw_to_lines', 'constructed_energy', 'constructed_regret', 'constructed_covered'], 'Omission': ['missing_invariant', 'missing_close', 'regression_reduction'], 'Directions': ['independent_separator', 'independent_surjective', 'training_gap', 'independent_fit', 'independent_optimum'], 'RegressionLimit': ['regression_limit', 'regression_prescribed', 'regression_closed_form']}
stdlib = {'propext','Classical.choice','Quot.sound'}
print(run(['lean','--version']))
print("Mathlib",run(['git','rev-parse','HEAD']))
start = time.perf_counter()
count = 0
for name, expected in checks.items():
    filename = name+'.lean'
    path = repo / filename
    src = sources[name]
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
    digest = hashlib.sha256(src.encode('utf-8')).hexdigest()
    print(name, "Source SHA256", digest,flush=True)
    if '#print axioms' not in src:
        src += '\n' + '\n'.join('#print axioms GroupedSelection.'+th for th in expected) + '\n'
    path.write_bytes(src.encode('utf-8'))

    t = time.perf_counter()
    result = subprocess.run(['lake','env','lean','-DwarningAsError=true',filename,
                   '-o','.lake/build/lib/lean/'+name+'.olean'],
                   cwd=repo,env=env,encoding="utf-8",capture_output=True)
    print(result.stdout,end='')
    if result.stderr: print(result.stderr)
    print(name,"Exit:",result.returncode,"Seconds:",round(time.perf_counter()-t,2),flush=True)
    result.check_returncode()
    for theorem in expected:
        match = re.search(r"'GroupedSelection\."+re.escape(theorem)+r"' depends on axioms:\s*\[([^\]]*)\]",result.stdout)
        assert match, theorem
        assert {s.strip() for s in match.group(1).split(',')} <= stdlib, theorem
        count += 1
print("Total seconds:",round(time.perf_counter()-start,2))
print("PASS - verified",len(checks),"files and",count,"axiom lists")
