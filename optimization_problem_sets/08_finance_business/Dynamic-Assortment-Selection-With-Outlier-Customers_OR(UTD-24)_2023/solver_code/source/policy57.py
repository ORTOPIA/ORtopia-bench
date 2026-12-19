"""Retailer decision function. It receives public revenue and capacity only; indices are zero-based."""
def offer(revenues,capacity):
    if capacity<=0 or capacity>=len(revenues):raise ValueError("This solver covers 0<K<N")
    return tuple(sorted(sorted(range(len(revenues)), key=lambda i:(-revenues[i],i))[:capacity]))

