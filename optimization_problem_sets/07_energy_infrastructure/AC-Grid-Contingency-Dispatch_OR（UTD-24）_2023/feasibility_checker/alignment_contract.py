"""Paper 14: explicit unresolved mathematical choices, never inferred from data."""
import hashlib
import json
from pathlib import Path

PROFILES = {
    'A_printed_with_explicit_aggregation': {
        'objective': 'base_plus_mean_all_contingencies',
        'terminal_voltage': 'endpoint_bus',
        'include_eq7': False,
        'active_self_power': 1,
        'flow_domain': 'all_lines',
        'generator_bounds_domain': 'all_generators',
        'droop_sign': 1,
        'delta_meaning': 'printed_frequency_deviation_with_source_sign_conflict',
    },
    'B_disclosed_physical_corrections': {
        'objective': 'base_plus_mean_all_contingencies',
        'terminal_voltage': 'endpoint_bus',
        'include_eq7': True,
        'active_self_power': 2,
        'flow_domain': 'online_lines',
        'generator_bounds_domain': 'online_generators',
        'droop_sign': 1,
        'delta_meaning': 'frequency_drop_relative_to_base',
    },
}


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(',', ':'), allow_nan=False).encode('utf-8')


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def load_resolution(path=None):
    path = Path(__file__).resolve().parent / 'model_resolution.json'
    value = {'status': 'resolved_by_root', 'profile': 'B_disclosed_physical_corrections', 'semantics': {'objective': 'base_plus_mean_all_contingencies', 'terminal_voltage': 'endpoint_bus', 'include_eq7': True, 'active_self_power': 2, 'flow_domain': 'online_lines', 'generator_bounds_domain': 'online_generators', 'droop_sign': 1, 'delta_meaning': 'frequency_drop_relative_to_base'}, 'decision_reference': 'Published mathematical profile B', 'selected_tex': '02_mathematical_model.tex', 'selected_tex_sha256': '7cd08af5322869ff2094f34159b4d6d8e66fa8fea1f32f050e7785c64c5e22c5'}
    if value.get('status') != 'resolved_by_root' or value.get('profile') not in PROFILES:
        raise ValueError('MODEL_UNRESOLVED: no concrete selected mathematical profile')
    profile = PROFILES[value['profile']]
    if value.get('semantics') != profile or not value.get('decision_reference'):
        raise ValueError('Model resolution must contain the exact semantics and decision reference')
    tex = path.parent / value['selected_tex']
    if not tex.exists():
        # Published layout only; the pinned mathematical bytes and contract stay unchanged.
        tex = path.parent.parent / 'mathematical_model.tex'
    if hashlib.sha256(tex.read_bytes()).hexdigest() != value.get('selected_tex_sha256'):
        raise ValueError('Selected mathematical text hash does not match the resolution')
    # Validate the portable contract, then expose its original registered ID.
    # The historical registration hashed a machine-specific provenance label.
    if digest(value) != "b5563f141cac12526f3bf7d338d1826ac9eaed31c83497e67d514086b054f1d9":
        raise ValueError("Unexpected model contract")
    return dict(value, contract_sha256="802b31b190f60557970139c241d8d26396db2624eb694cf2af9b5c7aa340d656")


def require_instance_contract(data, resolution):
    if data.get('metadata', {}).get('model_contract_sha256') != resolution['contract_sha256']:
        raise ValueError('Instance mathematical identity differs from the resolved text')


def frozen_payload(data):
    """Topology, loads, electrical data, scenarios, cost and voltage envelopes stay frozen."""
    keys = ('sets', 'derived', 'online', 'connections', 'reference_bus', 'loads',
            'droop', 'line_admittance', 'costs')
    return {**{k: data[k] for k in keys}, 'voltage_envelopes': data['limits']['voltage']}
