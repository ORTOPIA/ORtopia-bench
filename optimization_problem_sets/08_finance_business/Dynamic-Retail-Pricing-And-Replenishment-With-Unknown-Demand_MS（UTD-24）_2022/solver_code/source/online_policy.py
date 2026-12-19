"""A single observable-history policy shared by all environments."""
from fractions import Fraction

def decision(period, observed_inventory, previous_demand=None):
    """Return price and order-up-to without environment parameters or a forecast of future demand."""
    if type(period) is not int or period<1:raise ValueError("A positive integer period is required")
    if period==1:
        if previous_demand is not None:raise ValueError("There is no initial demand observation")
        target=Fraction(1)
    else:
        if previous_demand is None:raise ValueError("The last realized demand is required")
        target=previous_demand
    return Fraction(1),max(observed_inventory,target)
