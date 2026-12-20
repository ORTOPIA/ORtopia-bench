# Locating and routing mobile parcel lockers

A delivery company selects parking sites for mobile parcel lockers. Each participating customer gives the coordinates and pickup window of each stop. Assign each stop to a nearest site. Each occupied site is the arithmetic mean of its assigned stops. The Euclidean distance to the site may not exceed the customer’s walking range, which may not exceed the service radius. Minimize the number of sites, then minimize the sum of squared distances at that number of sites.

Keep the sites fixed for routing. At each site intersect customer windows with the permitted parking interval and divide the available time into tasks of the prescribed service duration. Each task has a given parcel count, service duration and soft window for its start.

Choose which lockers to deploy within the fleet limit, their visit sequences and continuous visit times. Unused lockers have no route. Each active locker leaves the depot at time zero and ultimately returns. It can reload there any number of times. Each task must be served exactly once across the fleet. Each round between consecutive depot visits contains at least one task and carries at most the common parcel capacity. Each return has its own time and reloading takes no time. A visit starts no earlier than the preceding start plus service and travel times. Travel time is leg distance divided by the given positive speed. Waiting is allowed.

Minimize the weighted sum of three costs using the given weights. Pay a fixed fee once per active locker. Charge each directed leg, including every depot trip, at its distance times its unit rate. Penalize each task by the amount its actual start precedes or exceeds its window.
